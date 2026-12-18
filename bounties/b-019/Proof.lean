import LeanBunker.Action

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  have hbind : ∀ {α β : Type} (m : LeanSVM.SolanaM α) (f : α → LeanSVM.SolanaM β)
      (st : SvmState) (b : β) (st' : SvmState),
      (m >>= f) st = .ok b st' → ∃ a st₁, m st = .ok a st₁ ∧ f a st₁ = .ok b st' := by
    intro α β m f st b st' hh
    cases hm : m st with
    | ok a st₁ =>
      exact ⟨a, st₁, rfl, by
        simpa [Bind.bind, LeanSVM.SolanaM.instMonad, Monad.toBind,
          LeanSVM.SolanaM.bind, hm] using hh⟩
    | err c st₁ =>
      simp [Bind.bind, LeanSVM.SolanaM.instMonad, Monad.toBind,
        LeanSVM.SolanaM.bind, hm] at hh
  have hmap : ∀ {α β : Type} (f : α → β) (m : LeanSVM.SolanaM α)
      (st : SvmState) (b : β) (st' : SvmState),
      (f <$> m) st = .ok b st' →
      ∃ a st₁, m st = .ok a st₁ ∧ f a = b ∧ st₁ = st' := by
    intro α β f m st b st' hh
    cases hm : m st with
    | ok a st₁ => exact ⟨a, st₁, rfl, by
        simpa [Functor.map, LeanSVM.SolanaM.instMonad, Bind.bind, Monad.toBind, LeanSVM.SolanaM.bind, LeanSVM.SolanaM.pure,
          hm] using hh⟩
    | err c st₁ =>
      simp [Functor.map, LeanSVM.SolanaM.instMonad, Bind.bind, Monad.toBind, LeanSVM.SolanaM.bind, LeanSVM.SolanaM.pure,
        hm] at hh
  have hreq : ∀ (c : Bool) (e : UInt64) (st st' : SvmState),
      LeanSVM.SolanaM.require c e st = .ok () st' → c = true ∧ st' = st := by
    intro c e st st' hh
    cases c <;> simp_all [LeanSVM.SolanaM.require, LeanSVM.SolanaM.pure,
      LeanSVM.SolanaM.fail]
  have htake : ∀ (off size : UInt64) (b : Bool) (vo no : UInt64) (st st' : SvmState),
      LeanBunker.Action.takeOpt p len off size st = .ok (b, vo, no) st' →
      st' = st ∧ st.readU8 (p + off) = (if b then 1 else 0) ∧
        no = off + 1 + (if b then size else 0) := by
    intro off size b vo no st st' hh
    unfold LeanBunker.Action.takeOpt at hh
    obtain ⟨u, st₁, h1, hh2⟩ := hbind _ _ _ _ _ hh
    obtain ⟨-, rfl⟩ := hreq _ _ _ _ h1
    try dsimp only at hh2
    obtain ⟨flag, st₂, h2, hh3⟩ := hbind _ _ _ _ _ hh2
    simp only [LeanSVM.loadU8, LeanSVM.rawLoadU8, LeanSVM.SvmStep.ok.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    by_cases hf : st₁.readU8 (p + off) = 0
    · simp [hf, beq_iff_eq, LeanSVM.SolanaM.pure] at hh3
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hh3
      simp [hf]
    · simp [hf, beq_iff_eq] at hh3
      obtain ⟨u, st₃, h3, ha, rfl⟩ := hmap _ _ _ _ _ hh3
      obtain ⟨hcond, rfl⟩ := hreq _ _ _ _ h3
      obtain ⟨rfl, rfl, rfl⟩ := ha
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨rfl, by simpa using hcond.1, by simp⟩
  have hadd : ∀ x c₁ c₂ : UInt64, x + c₁ + c₂ = x + (c₁ + c₂) := fun x c₁ c₂ =>
    UInt64.toBitVec_inj.mp (BitVec.add_assoc x.toBitVec c₁.toBitVec c₂.toBitVec)
  unfold LeanBunker.Action.decode at h
  obtain ⟨u, st₁, h1, hr1⟩ := hbind _ _ _ _ _ h
  obtain ⟨-, rfl⟩ := hreq _ _ _ _ h1
  try dsimp only at hr1
  obtain ⟨tag, st₂, h2, hr2⟩ := hbind _ _ _ _ _ hr1
  simp only [LeanSVM.loadU8, LeanSVM.rawLoadU8, LeanSVM.SvmStep.ok.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  by_cases ht0 : st₁.readU8 p = 0
  · simp [ht0, beq_iff_eq, LeanBunker.Action.TAG_WITHDRAW] at hr2
    obtain ⟨u, st₃, h3, hr3⟩ := hbind _ _ _ _ _ hr2
    obtain ⟨hlen, rfl⟩ := hreq _ _ _ _ h3
    obtain ⟨lamports, st₄, h4, rfl, rfl⟩ := hmap _ _ _ _ _ hr3
    simp only [LeanSVM.loadU64, LeanSVM.rawLoadU64, LeanSVM.SvmStep.ok.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact Or.inl ⟨rfl, by simpa [beq_iff_eq, LeanBunker.Action.WITHDRAW_LEN] using hlen⟩
  · by_cases ht1 : st₁.readU8 p = 1
    · simp [ht0, ht1, beq_iff_eq, LeanBunker.Action.TAG_WITHDRAW,
        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER] at hr2
      obtain ⟨u, st₃, h3, rfl, rfl⟩ := hmap _ _ _ _ _ hr2
      obtain ⟨hlen, rfl⟩ := hreq _ _ _ _ h3
      exact Or.inr (Or.inl ⟨rfl, by
        simpa [beq_iff_eq, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN] using hlen⟩)
    · by_cases ht2 : st₁.readU8 p = 2
      · simp [ht0, ht1, ht2, beq_iff_eq, LeanBunker.Action.TAG_WITHDRAW,
          LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
          LeanBunker.Action.TAG_SET_LOCKUP] at hr2
        obtain ⟨⟨b1, vo1, no1⟩, st₃, h3, hr3⟩ := hbind _ _ _ _ _ hr2
        obtain ⟨rfl, hflag1, hno1⟩ := htake 33 8 b1 vo1 no1 st₁ st₃ h3
        dsimp only at hr3
        obtain ⟨⟨b2, vo2, no2⟩, st₄, h4, hr4⟩ := hbind _ _ _ _ _ hr3
        obtain ⟨rfl, hflag2, hno2⟩ := htake no1 8 b2 vo2 no2 st₃ st₄ h4
        dsimp only at hr4
        obtain ⟨⟨b3, vo3, no3⟩, st₅, h5, hr5⟩ := hbind _ _ _ _ _ hr4
        obtain ⟨rfl, hflag3, hno3⟩ := htake no2 32 b3 vo3 no3 st₄ st₅ h5
        dsimp only at hr5
        obtain ⟨u, st₆, h6, hr6⟩ := hbind _ _ _ _ _ hr5
        obtain ⟨hlen, rfl⟩ := hreq _ _ _ _ h6
        cases b1 <;> cases b2 <;> cases b3 <;>
          simp [Bind.bind, LeanSVM.SolanaM.instMonad, Monad.toBind,
            LeanSVM.SolanaM.bind, LeanSVM.SolanaM.pure, LeanSVM.loadU64,
            LeanSVM.rawLoadU64] at hr6
        all_goals obtain ⟨rfl, rfl⟩ := hr6
        all_goals
          simp [hno1] at hflag2 hno2
          simp [hno2] at hflag3 hno3
          simp [hno3, beq_iff_eq] at hlen
          refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩)) <;>
            simp [hflag1, hflag2, hflag3, hlen, hadd]
      · by_cases ht3 : st₁.readU8 p = 3
        · simp [ht0, ht1, ht2, ht3, beq_iff_eq, LeanBunker.Action.TAG_WITHDRAW,
            LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
            LeanBunker.Action.TAG_SET_LOCKUP,
            LeanBunker.Action.TAG_REPLACE_KEY] at hr2
          obtain ⟨u, st₃, h3, hr3⟩ := hbind _ _ _ _ _ hr2
          obtain ⟨hlen, rfl⟩ := hreq _ _ _ _ h3
          obtain ⟨index, st₄, h4, rfl, rfl⟩ := hmap _ _ _ _ _ hr3
          simp only [LeanSVM.loadU8, LeanSVM.rawLoadU8,
            LeanSVM.SvmStep.ok.injEq] at h4
          obtain ⟨rfl, rfl⟩ := h4
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
            simpa [beq_iff_eq, LeanBunker.Action.REPLACE_KEY_LEN,
              LeanBunker.RAW_PUBKEY_LEN] using hlen⟩)))
        · by_cases ht4 : st₁.readU8 p = 4
          · simp [ht0, ht1, ht2, ht3, ht4, beq_iff_eq,
              LeanBunker.Action.TAG_WITHDRAW,
              LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
              LeanBunker.Action.TAG_SET_LOCKUP,
              LeanBunker.Action.TAG_REPLACE_KEY,
              LeanBunker.Action.TAG_SET_THRESHOLD] at hr2
            obtain ⟨u, st₃, h3, hr3⟩ := hbind _ _ _ _ _ hr2
            obtain ⟨hlen, rfl⟩ := hreq _ _ _ _ h3
            obtain ⟨threshold, st₄, h4, rfl, rfl⟩ := hmap _ _ _ _ _ hr3
            simp only [LeanSVM.loadU8, LeanSVM.rawLoadU8,
              LeanSVM.SvmStep.ok.injEq] at h4
            obtain ⟨rfl, rfl⟩ := h4
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by
              simpa [beq_iff_eq, LeanBunker.Action.SET_THRESHOLD_LEN] using hlen⟩)))
          · simp [ht0, ht1, ht2, ht3, ht4, beq_iff_eq,
              LeanBunker.Action.TAG_WITHDRAW,
              LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
              LeanBunker.Action.TAG_SET_LOCKUP,
              LeanBunker.Action.TAG_REPLACE_KEY,
              LeanBunker.Action.TAG_SET_THRESHOLD,
              LeanSVM.SolanaM.fail] at hr2
