import Paper7.AlgebraPermissionExposedFirstFitRank

/-! A final load is the exact initial interval of ranks occupied by the
old endpoints, including parallel edges and equal endpoint buckets. -/
namespace Paper7.PermissionBareOccupied
open PermissionExposedFirstFit
variable {q:ℕ} [NeZero q]

omit [NeZero q] in
theorem new_side (e:Pair q) (r:Fin q) (t:ℕ) (h:t<charge e r):
    ∃s:Bool,owner e s=r ∧ offset e s=t:=by
  obtain ⟨u,v⟩:=e
  by_cases h₀:r=u <;> by_cases h₁:r=v
  · subst u;subst v
    simp only [charge,if_true] at h
    have two:t=0 ∨ t=1:=by omega
    rcases two with eq|eq
    · exact ⟨false,rfl,by simp [offset,eq]⟩
    · exact ⟨true,rfl,by simp [offset,eq]⟩
  · have z:t=0:=by
      change t<(if r=u then 1 else 0)+(if r=v then 1 else 0) at h
      rw [if_pos h₀,if_neg h₁] at h;omega
    exact ⟨false,h₀.symm,by simp [offset,z]⟩
  · have z:t=0:=by
      change t<(if r=u then 1 else 0)+(if r=v then 1 else 0) at h
      rw [if_neg h₀,if_pos h₁] at h;omega
    have ne:u≠v:=fun eq=>h₀ (h₁.trans eq.symm)
    exact ⟨true,h₁.symm,by simp [offset,ne,z]⟩
  · simp [charge,h₀,h₁] at h

theorem interval (R:ℕ) (es:ℕ→Pair q) (K:ℕ) (r c:Fin q) (z:ℕ):
    (∃i:Fin K,∃s:Bool,owner (es i.val) s=r ∧ color R es i.val=c ∧ ordinal R es i.val s=z) ↔
      z<state R es K r c:=by
  constructor
  · rintro ⟨i,s,hr,hc,hz⟩
    have lt:=before_next R es i.val s
    rw [hr,hc,hz] at lt
    exact lt.trans_le (state_mono R es r c i.isLt)
  · induction K with
    | zero=>intro bad;exact False.elim (Nat.not_lt_zero _ bad)
    | succ n ih=>
      intro lt
      by_cases old:z<state R es n r c
      · obtain ⟨i,s,hr,hc,hz⟩:=ih old
        exact ⟨i.castSucc,s,hr,hc,hz⟩
      change z<put (state R es n) (es n) (color R es n) r c at lt
      unfold put at lt
      by_cases col:c=color R es n
      · rw [if_pos col] at lt
        let t:=z-state R es n r c
        have ht:t<charge (es n) r:=by dsimp only [t];omega
        obtain ⟨s,hr,hoff⟩:=new_side (es n) r t ht
        refine ⟨Fin.last n,s,hr,col.symm,?_⟩
        change state R es n (owner (es n) s) (color R es n)+offset (es n) s=z
        rw [hr,←col,hoff];dsimp only [t];omega
      · rw [if_neg col,Nat.add_zero] at lt;exact False.elim (old lt)

end Paper7.PermissionBareOccupied
#print axioms Paper7.PermissionBareOccupied.interval
