import Geppetto

open LeanSVM

/-- Read-over-write for disjoint 8-byte words, in `Nat` form. -/
private theorem closeExact_peelRead (st : SvmState) (a b v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (st.writeU64 a v).readU64 b = st.readU64 b :=
  LeanSVM.Verify.readU64_writeU64_disjoint_span st a b v ha hb (by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold LeanSVM.Verify.spansDisjoint
    omega)

/-- Byte read-over-write outside the written word, in `Nat` form. -/
private theorem closeExact_peelMem (st : SvmState) (a x v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hd : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (st.writeU64 a v).mem x = st.mem x :=
  LeanSVM.Verify.mem_writeU64_outside_span st a x v ha (by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    intro hx
    unfold LeanSVM.Verify.inSpan at hx
    omega)

/-- The four owner zero-writes zero every owner byte. -/
private theorem closeExact_ownerZero (st : SvmState) (target k : UInt64)
    (ht : target.toNat + 96 ≤ 2 ^ 64) (hk : k.toNat < 32) :
    ((((st.writeU64 (target + ABI.accOwnerOffset) 0).writeU64
        (target + ABI.accOwnerOffset + 8) 0).writeU64
        (target + ABI.accOwnerOffset + 16) 0).writeU64
        (target + ABI.accOwnerOffset + 24) 0).mem
      (target + ABI.accOwnerOffset + k) = 0 := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hOff : ABI.accOwnerOffset.toNat = 40 := rfl
  have h40 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), hOff]
  have h48 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h40, h8]
  have h56 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h40, h16]
  have h64 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h40, h24]
  have hx : (target + ABI.accOwnerOffset + k).toNat
      = target.toNat + 40 + k.toNat := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h40]
  by_cases hk8 : k.toNat < 8
  · rw [closeExact_peelMem _ _ _ _ (by omega) (by omega),
        closeExact_peelMem _ _ _ _ (by omega) (by omega),
        closeExact_peelMem _ _ _ _ (by omega) (by omega)]
    exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
  · by_cases hk16 : k.toNat < 16
    · rw [closeExact_peelMem _ _ _ _ (by omega) (by omega),
          closeExact_peelMem _ _ _ _ (by omega) (by omega)]
      exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
    · by_cases hk24 : k.toNat < 24
      · rw [closeExact_peelMem _ _ _ _ (by omega) (by omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
      · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- Numeric forms of the hypotheses.
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hOff40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hOff72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hOff80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hOff88 : ABI.accDataOffset.toNat = 88 := rfl
  have htgtNat : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrecNat : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have h1 := UInt64.le_iff_toNat_le.mp hrec
    have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hAddr : ∀ c : UInt64, c.toNat ≤ 96 →
      (target + c).toNat = target.toNat + c.toNat :=
    fun c hc => LeanSVM.Verify.u64_add_toNat_noWrap (by omega)
  have hT40 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
    rw [hAddr _ (by omega), hOff40]
  have hT72 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := by
    rw [hAddr _ (by omega), hOff72]
  have hT80 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := by
    rw [hAddr _ (by omega), hOff80]
  have hT88 : (target + ABI.accDataOffset).toNat = target.toNat + 88 := by
    rw [hAddr _ (by omega), hOff88]
  have hT48 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 := by
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), hT40, h8]
  have hT56 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 := by
    have h16 : (16 : UInt64).toNat = 16 := rfl
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), hT40, h16]
  have hT64 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 := by
    have h24 : (24 : UInt64).toNat = 24 := rfl
    rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), hT40, h24]
  have hdisjNat : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    rcases hdisj with hd | hd
    · left
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have h2 : (recipient + ABI.accLamportsOffset + 8).toNat
          = (recipient + ABI.accLamportsOffset).toNat + 8 := by
        rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), h8]
      omega
    · right
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have h2 : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
        rw [LeanSVM.Verify.u64_add_toNat_noWrap (by omega), hT88, h8]
      omega
  -- Extract the exact write chain, following `close_requires_writable_and_no_overflow`.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, _⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, _⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [hspec.2.2.2] at h
            have hnew : newRec = s.readU64 (recipient + ABI.accLamportsOffset)
                + s.readU64 (target + ABI.accLamportsOffset) := hspec.2.1
            unfold LeanSVM.AccountView.setLamports LeanSVM.rawStoreU64
              LeanSVM.AccountView.dataLen LeanSVM.AccountView.dataPtr
              LeanSVM.AccountView.ownerPtr LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
            -- `h` is now the write chain, with the optional discriminator write.
            have hs' : s' = (((((((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                    (recipient + ABI.accLamportsOffset) newRec).writeU64
                    (target + ABI.accDataOffset) 0).writeU64
                    (target + ABI.accDataLenOffset) 0).writeU64
                    (target + ABI.accOwnerOffset) 0).writeU64
                    (target + ABI.accOwnerOffset + 8) 0).writeU64
                    (target + ABI.accOwnerOffset + 16) 0).writeU64
                    (target + ABI.accOwnerOffset + 24) 0
                ∨ s' = ((((((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                    (recipient + ABI.accLamportsOffset) newRec).writeU64
                    (target + ABI.accDataLenOffset) 0).writeU64
                    (target + ABI.accOwnerOffset) 0).writeU64
                    (target + ABI.accOwnerOffset + 8) 0).writeU64
                    (target + ABI.accOwnerOffset + 16) 0).writeU64
                    (target + ABI.accOwnerOffset + 24) 0 := by
              by_cases hdlen : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                  (recipient + ABI.accLamportsOffset) newRec).readU64
                  (target + ABI.accDataLenOffset) ≥ 8
              · simp only [hdlen, ↓reduceIte] at h
                dsimp only [SolanaM.bind] at h
                cases h
                exact Or.inl rfl
              · simp only [hdlen, ↓reduceIte] at h
                dsimp only [SolanaM.bind] at h
                cases h
                exact Or.inr rfl
            rcases hs' with hs' | hs' <;> rw [hs'] <;>
              refine ⟨?_, ?_, ?_, fun k hk => closeExact_ownerZero _ target k
                (by omega) (UInt64.lt_iff_toNat_lt.mp hk)⟩ <;>
              (repeat rw [closeExact_peelRead _ _ _ _ (by omega) (by omega) (by omega)])
            all_goals first
              | exact SvmState.readU64_writeU64_same _ _ _
              | (rw [SvmState.readU64_writeU64_same]; exact hnew)
        · simp [SolanaM.require, SolanaM.fail] at h
