import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private def Good {α : Type} (m : SolanaM α) : Prop :=
  ∀ s, (∃ a s', m s = .ok a s') ∨ (∃ c s', c ≠ 0 ∧ m s = .err c s')

private theorem good_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Good m) (hf : ∀ a, Good (f a)) : Good (m >>= f) := by
  intro s
  rcases hm s with ⟨a, s1, h⟩ | ⟨c, s1, hc, h⟩
  · rcases hf a s1 with ⟨b, s2, h2⟩ | ⟨c, s2, hc, h2⟩
    · exact Or.inl ⟨b, s2, by show SolanaM.bind m f s = _; unfold SolanaM.bind; rw [h]; exact h2⟩
    · exact Or.inr ⟨c, s2, hc, by show SolanaM.bind m f s = _; unfold SolanaM.bind; rw [h]; exact h2⟩
  · exact Or.inr ⟨c, s1, hc, by show SolanaM.bind m f s = _; unfold SolanaM.bind; rw [h]⟩

private theorem good_pure {α : Type} (a : α) : Good (Pure.pure a : SolanaM α) :=
  fun s => Or.inl ⟨a, s, rfl⟩

private theorem good_fail {α : Type} {c : UInt64} (hc : c ≠ 0) :
    Good (SolanaM.fail c : SolanaM α) :=
  fun s => Or.inr ⟨c, s, hc, rfl⟩

private theorem good_require {cond : Bool} {c : UInt64} (hc : c ≠ 0) :
    Good (SolanaM.require cond c) := by
  intro s
  unfold SolanaM.require
  cases cond
  · exact Or.inr ⟨c, s, hc, rfl⟩
  · exact Or.inl ⟨(), s, rfl⟩

private theorem good_rawLoadU8 (p : Ptr) : Good (rawLoadU8 p) :=
  fun s => Or.inl ⟨s.readU8 p, s, rfl⟩

private theorem good_rawLoadU64 (p : Ptr) : Good (rawLoadU64 p) :=
  fun s => Or.inl ⟨s.readU64 p, s, rfl⟩

private theorem good_rawStoreU64 (p : Ptr) (v : UInt64) : Good (rawStoreU64 p v) :=
  fun s => Or.inl ⟨(), s.writeU64 p v, rfl⟩

private theorem good_nextCursor (acc : AccountView) : Good (AccountView.nextCursor acc) :=
  fun s => Or.inl ⟨_, s, AccountView.nextCursor_exact acc s⟩

private theorem good_pubkeyEq (p1 p2 : Ptr) : Good (pubkeyEq p1 p2) :=
  fun s => Or.inl ⟨decide (readPubkey s p1 = readPubkey s p2), s,
    (pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩⟩

private theorem good_skipAccounts (cursor : Ptr) (rem : UInt64) :
    Good (Input.skipAccounts cursor rem) := by
  suffices ∀ (n : Nat) (c : Ptr) (r : UInt64), r.toNat = n →
      Good (Input.skipAccounts c r) from this rem.toNat cursor rem rfl
  intro n
  induction n with
  | zero =>
    intro c r hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    intro s
    refine Or.inl ⟨c, s, ?_⟩
    unfold Input.skipAccounts
    simp [Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro c r hr
    have hne : r ≠ 0 := fun h0 => by subst h0; cases hr
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    refine good_bind (good_nextCursor c) fun next => ?_
    apply ih
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
    omega

private theorem good_parse2 (input : Ptr) : Good (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  refine good_bind (good_rawLoadU64 input) fun n => ?_
  refine good_bind (good_require (by decide)) fun _ => ?_
  dsimp only
  refine good_bind (good_nextCursor _) fun acc1 => ?_
  refine good_bind (good_nextCursor acc1) fun after1 => ?_
  refine good_bind (good_skipAccounts after1 (n - 2)) fun after => ?_
  refine good_bind (good_rawLoadU64 after) fun ixLen => ?_
  exact good_pure _

private theorem good_requireNonDup (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    Good (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  exact good_bind (good_rawLoadU8 acc) fun _ => good_require herr

private theorem good_requireWritable (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    Good (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable AccountView.isWritable
  refine good_bind ?_ fun _ => good_require herr
  exact good_bind (good_rawLoadU8 _) fun _ => good_pure _

private theorem good_requireSigner (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    Good (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner AccountView.isSigner
  refine good_bind ?_ fun _ => good_require herr
  exact good_bind (good_rawLoadU8 _) fun _ => good_pure _

private theorem good_requireKeyEq (p1 p2 : Ptr) {err : UInt64} (herr : err ≠ 0) :
    Good (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  exact good_bind (good_pubkeyEq p1 p2) fun _ => good_require herr

private theorem good_pubkeyCopy (dst src : Ptr) : Good (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine good_bind (good_rawLoadU64 src) fun _ => ?_
  refine good_bind (good_rawStoreU64 dst _) fun _ => ?_
  refine good_bind (good_rawLoadU64 (src + 8)) fun _ => ?_
  refine good_bind (good_rawStoreU64 (dst + 8) _) fun _ => ?_
  refine good_bind (good_rawLoadU64 (src + 16)) fun _ => ?_
  refine good_bind (good_rawStoreU64 (dst + 16) _) fun _ => ?_
  refine good_bind (good_rawLoadU64 (src + 24)) fun _ => ?_
  exact good_rawStoreU64 (dst + 24) _

private theorem good_initialize (quota authority : AccountView) (budget perRequest : UInt64) :
    Good (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota AccountView.readDataU64 AccountView.writeDataU64
  refine good_bind (good_requireSigner quota (by decide)) fun _ => ?_
  refine good_bind (good_rawLoadU64 _) fun _ => ?_
  refine good_bind (good_require (by decide)) fun _ => ?_
  refine good_bind (good_require (by decide)) fun _ => ?_
  refine good_bind (good_pubkeyCopy _ _) fun _ => ?_
  refine good_bind (good_rawStoreU64 _ _) fun _ => ?_
  refine good_bind (good_rawStoreU64 _ _) fun _ => ?_
  refine good_bind (good_rawStoreU64 _ _) fun _ => ?_
  refine good_bind (good_rawStoreU64 _ _) fun _ => ?_
  exact good_rawStoreU64 _ _

private theorem good_reserveInner (budget perRequest reserved expected sequence amount : UInt64) :
    Good (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  intro s
  unfold Foundra.SpendQuota.reserve
  by_cases h1 : sequence ≠ expected
  · rw [ite_eq_left h1]
    exact Or.inr ⟨_, s, by decide, rfl⟩
  by_cases h2 : amount = 0 ∨ perRequest < amount
  · rw [ite_eq_right h1, ite_eq_left h2]
    exact Or.inr ⟨_, s, by decide, rfl⟩
  by_cases h3 : reserved + amount < reserved ∨ expected + 1 ≤ expected
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    exact Or.inr ⟨_, s, by decide, rfl⟩
  by_cases h4 : budget < reserved + amount
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
    exact Or.inr ⟨_, s, by decide, rfl⟩
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    exact Or.inl ⟨_, s, rfl⟩

private theorem good_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    Good (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota AccountView.readDataU64 AccountView.writeDataU64
  refine good_bind (good_rawLoadU64 _) fun _ => ?_
  refine good_bind (good_require (by decide)) fun _ => ?_
  refine good_bind (good_requireKeyEq _ _ (by decide)) fun _ => ?_
  refine good_bind (good_rawLoadU64 _) fun budget => ?_
  refine good_bind (good_rawLoadU64 _) fun perRequest => ?_
  refine good_bind (good_rawLoadU64 _) fun reserved => ?_
  refine good_bind (good_rawLoadU64 _) fun expected => ?_
  refine good_bind (good_reserveInner budget perRequest reserved expected sequence amount) fun _ => ?_
  refine good_bind (good_rawStoreU64 _ _) fun _ => ?_
  exact good_rawStoreU64 _ _

private theorem good_entrypoint (input : Ptr) :
    Good (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint Input.numAccounts AccountView.dataLen loadU64
  refine good_bind (good_rawLoadU64 input) fun _ => ?_
  refine good_bind (good_require (by decide)) fun _ => ?_
  refine good_bind (good_parse2 input) fun ⟨quota, authority, ix, programId⟩ => ?_
  refine good_bind (good_require (by decide)) fun _ => ?_
  refine good_bind (good_requireNonDup quota (by decide)) fun _ => ?_
  refine good_bind (good_requireNonDup authority (by decide)) fun _ => ?_
  refine good_bind (good_requireWritable quota (by decide)) fun _ => ?_
  refine good_bind (good_requireSigner authority (by decide)) fun _ => ?_
  refine good_bind (good_requireKeyEq _ _ (by decide)) fun _ => ?_
  refine good_bind (good_rawLoadU64 _) fun _ => ?_
  refine good_bind (good_require (by decide)) fun _ => ?_
  refine good_bind (good_rawLoadU64 _) fun operation => ?_
  refine good_bind (good_rawLoadU64 _) fun first => ?_
  refine good_bind (good_rawLoadU64 _) fun second => ?_
  by_cases h1 : operation == 1
  · simp only [h1, ↓reduceIte]
    exact good_initialize quota authority first second
  by_cases h2 : operation == 2
  · rw [ite_eq_right h1, ite_eq_left h2]
    exact good_reserveQuota quota authority first second
  · simp only [h1, h2]
    exact good_fail (by decide)

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have hOk : entrypoint input state = .ok () result := by
    rcases good_entrypoint input state with ⟨u, s', h⟩ | ⟨c, s', hc, h⟩
    · unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      cases u
      cases accepted
      exact h
    · unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      cases accepted
      exact absurd rfl hc
  unfold Foundra.SpendQuota.entrypoint at hOk
  simp only [bind_ok_iff] at hOk
  obtain ⟨count, s1, hCount, hOk⟩ := hOk
  obtain ⟨_, s2, hReqCount, hOk⟩ := hOk
  obtain ⟨⟨quota, auth, ix, programId⟩, s3, hParse, hOk⟩ := hOk
  obtain ⟨_, s4, hReqIx, hOk⟩ := hOk
  obtain ⟨_, s5, hNonDupQuota, hOk⟩ := hOk
  obtain ⟨_, s6, hNonDupAuth, hOk⟩ := hOk
  obtain ⟨_, s7, hWritable, hOk⟩ := hOk
  obtain ⟨_, s8, hSignerStep, hOk⟩ := hOk
  obtain ⟨_, s9, hOwner, hOk⟩ := hOk
  obtain ⟨size, s10, hDataLen, hOk⟩ := hOk
  obtain ⟨_, s11, hReqSize, hOk⟩ := hOk
  obtain ⟨operation, s12, hOperation, hOk⟩ := hOk
  obtain ⟨arg1, s13, hArg1, hOk⟩ := hOk
  obtain ⟨arg2, s14, hArg2, hOk⟩ := hOk
  unfold Input.numAccounts at hCount
  obtain ⟨hCountVal, rfl⟩ := (rawLoadU64_ok_iff input count state s1).mp hCount
  obtain ⟨hCountEq, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hReqCount
  have countEq : count = 2 := beq_iff_eq.mp hCountEq
  subst countEq
  unfold Input.parse2 Input.numAccounts at hParse
  simp only [bind_ok_iff] at hParse
  obtain ⟨n, t1, hN, hParse⟩ := hParse
  obtain ⟨_, t2, hReqN, hParse⟩ := hParse
  obtain ⟨acc1, t3, hAcc1, hParse⟩ := hParse
  obtain ⟨after1, t4, hAfter1, hParse⟩ := hParse
  obtain ⟨after, t5, hSkip, hParse⟩ := hParse
  obtain ⟨ixLen, t6, hIxLen, hParse⟩ := hParse
  obtain ⟨hNVal, rfl⟩ := (rawLoadU64_ok_iff input n _ t1).mp hN
  have nEq : n = 2 := by rw [hNVal, ← hCountVal]
  subst nEq
  obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hReqN
  rw [second] at hAcc1
  cases hAcc1
  rw [AccountView.nextCursor_exact] at hAfter1
  cases hAfter1
  obtain rfl := Input.skipAccounts_preserves_state _ _ _ _ _ hSkip
  obtain ⟨_, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hIxLen
  obtain ⟨hTuple, rfl⟩ := (pure_ok_iff _ _ _ _).mp hParse
  cases hTuple
  obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hReqIx
  obtain ⟨_, rfl⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp hNonDupQuota
  obtain ⟨_, rfl⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp hNonDupAuth
  obtain ⟨_, rfl⟩ := (requireWritable_ok_iff _ _ _ _).mp hWritable
  obtain ⟨hSigner, rfl⟩ := (requireSigner_ok_iff _ _ _ _).mp hSignerStep
  obtain ⟨_, rfl⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hOwner
  unfold AccountView.dataLen at hDataLen
  obtain ⟨_, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hDataLen
  obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hReqSize
  unfold loadU64 at hOperation hArg1 hArg2
  obtain ⟨_, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hOperation
  obtain ⟨_, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hArg1
  obtain ⟨_, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hArg2
  by_cases hOp1 : operation == 1
  · simp only [hOp1, ↓reduceIte] at hOk
    exfalso
    have hInit := Foundra.SpendQuota.initializeQuotaRejectsInitialized
      _ authority arg1 arg2 _ (by rw [initialized]; decide)
    obtain ⟨hne, _⟩ := hInit
    exact hne (by simp [hOk])
  by_cases hOp2 : operation == 2
  · simp only [hOp1, hOp2, Bool.false_eq_true, ↓reduceIte] at hOk
    unfold Foundra.SpendQuota.reserveQuota at hOk
    simp only [bind_ok_iff] at hOk
    obtain ⟨version, r1, hVersion, hOk⟩ := hOk
    obtain ⟨_, r2, hReqVersion, hOk⟩ := hOk
    obtain ⟨_, r3, hKey, hOk⟩ := hOk
    unfold AccountView.readDataU64 at hVersion
    obtain ⟨_, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hVersion
    obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hReqVersion
    obtain ⟨hKeyEq, _⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hKey
    exact ⟨hSigner, hKeyEq⟩
  · simp only [hOp1, hOp2] at hOk
    cases hOk
