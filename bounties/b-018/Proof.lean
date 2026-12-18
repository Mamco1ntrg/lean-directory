import LeanMultisig.Model.Proofs

open LeanMultisig.Model
open LeanMultisig.Model.Proofs

/-- Invariant carried along a run of approve/reject votes: the approval list
has no duplicates, is disjoint from the rejection list, every approver holds
the vote permission, and an approved status implies the threshold is met. -/
private def VoteInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem voteInv_approve {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int} (hq : VoteInv ms q)
    (h : proposalApprove ms q member now = .ok q') : VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hperm, -⟩ := hq
  obtain ⟨h1, h2, h3⟩ :=
    proposalApprove_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
  have hmem : ms.memberHasPermission member .vote = true :=
    (proposalApprove_requires_vote ms q q' member now h).2
  have happ_eq : q'.approved = insertKeySorted member q.approved := by
    unfold proposalApprove at h
    split at h
    · cases h
    split at h
    · cases h
    cases hst : q.status with
    | active ts =>
        rw [hst] at h
        dsimp only at h
        split at h
        · cases h
        split at h
        · cases h
        cases h
        rfl
    | _ => rw [hst] at h; cases h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro k hk
    rw [happ_eq, mem_insertKeySorted] at hk
    cases hk with
    | inl hkm => subst hkm; exact hmem
    | inr hk => exact hperm k hk
  · intro ts happ
    exact proposalApprove_approved_implies_threshold ms q q' member now ts h happ

private theorem voteInv_reject {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int} (hq : VoteInv ms q)
    (h : proposalReject ms q member now = .ok q') : VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hperm, -⟩ := hq
  obtain ⟨h1, h2, h3⟩ :=
    proposalReject_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
  have hfields : q'.approved = removeKey member q.approved ∧
      ∀ ts, q'.status ≠ .approved ts := by
    unfold proposalReject at h
    split at h
    · cases h
    split at h
    · cases h
    cases hst : q.status with
    | active ts =>
        rw [hst] at h
        dsimp only at h
        split at h
        · cases h
        split at h
        · cases h
        cases h
        refine ⟨rfl, ?_⟩
        intro ts' happ
        dsimp only at happ
        split at happ
        · cases happ
        · cases happ
    | _ => rw [hst] at h; cases h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro k hk
    rw [hfields.1] at hk
    exact hperm k (mem_removeKey_imp member k q.approved hk)
  · intro ts happ
    exact absurd happ (hfields.2 ts)

private theorem voteInv_run {ms : Multisig} (votes : List (Bool × Pubkey × Int))
    {q p : Proposal} (hq : VoteInv ms q)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        q = .ok p) :
    VoteInv ms p := by
  induction votes generalizing q with
  | nil =>
      simp only [List.foldlM] at hrun
      have hqp : q = p := Except.ok.inj hrun
      subst hqp
      exact hq
  | cons v vs ih =>
      rw [List.foldlM_cons] at hrun
      cases hv : v.1 with
      | true =>
          simp only [hv, ↓reduceIte] at hrun
          cases hstep : proposalApprove ms q v.2.1 v.2.2 with
          | error e => rw [hstep] at hrun; cases hrun
          | ok q' =>
              rw [hstep] at hrun
              exact ih (voteInv_approve hq hstep) hrun
      | false =>
          simp only [hv, Bool.false_eq_true, ↓reduceIte] at hrun
          cases hstep : proposalReject ms q v.2.1 v.2.2 with
          | error e => rw [hstep] at hrun; cases hrun
          | ok q' =>
              rw [hstep] at hrun
              exact ih (voteInv_reject hq hstep) hrun

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hp0 : VoteInv ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro ts' happ'
    dsimp only at happ'
    cases happ'
  obtain ⟨hnd, -, -, hperm, hthr⟩ := voteInv_run votes hp0 hrun
  exact ⟨hnd, hperm, hthr ts happ⟩
