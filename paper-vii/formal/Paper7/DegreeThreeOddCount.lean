import Paper7.DegreeThreeOddLayout

/-! One special all-zero word and two copies of every old accepted
witness. The bijection includes n=0 and introduces no padding factor. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.OddVerifier
open NativeValueOracle
open scoped Classical
variable {n:ℕ}

def accept (b:(Fin n→Bool)→Bool) (z:Fin (n+2)→Bool):Bool:=
  if active z then b (old z) else Padding.clean (List.ofFn z)

theorem accepts_active (b:(Fin n→Bool)→Bool) (u:Bool) (x:Fin n→Bool):
    accept b (assign true u x)=b x:=by
  rw [accept,active_assign,if_pos rfl,old_assign]

theorem accepts_special (b:(Fin n→Bool)→Bool):
    accept b (assign false false (fun _=>false))=true:=by
  rw [accept,active_assign,if_neg (by decide),zero_assign]
  exact (Padding.clean_iff _).mpr rfl

def models (b:(Fin n→Bool)→Bool):Unit⊕(Bool×{x:Fin n→Bool//b x=true})≃
    {z:Fin (n+2)→Bool//accept b z=true}:=by
  let forward:Unit⊕(Bool×{x:Fin n→Bool//b x=true})→{z:Fin (n+2)→Bool//accept b z=true}:=
    fun q=>match q with
    | .inl _=>⟨assign false false (fun _=>false),accepts_special b⟩
    | .inr (u,x)=>⟨assign true u x.val,(accepts_active b u x.val).trans x.property⟩
  apply Equiv.ofBijective forward
  constructor
  · rintro (⟨⟩|⟨u,x⟩) (⟨⟩|⟨v,y⟩) eq
    · rfl
    · have h:=congrArg (fun q:{z:Fin (n+2)→Bool//accept b z=true}=>active q.val) eq
      change active (assign false false (fun _=>false))=active (assign true v y.val) at h
      rw [active_assign,active_assign] at h
      cases h
    · have h:=congrArg (fun q:{z:Fin (n+2)→Bool//accept b z=true}=>active q.val) eq
      change active (assign true u x.val)=active (assign false false (fun _=>false)) at h
      rw [active_assign,active_assign] at h
      cases h
    · apply congrArg Sum.inr
      have h:=congrArg Subtype.val eq
      change assign true u x.val=assign true v y.val at h
      refine Prod.ext ?_ (Subtype.ext ?_)
      · have h':=congrArg free h
        simpa only [free_assign] using h'
      · have h':=congrArg old h
        simpa only [old_assign] using h'
  · rintro ⟨z,hz⟩
    cases flag:active z with
    | false=>
      have clean:Padding.clean (List.ofFn z)=true:=by
        simpa only [accept,flag,Bool.false_eq_true,if_false] using hz
      have eq:z=(fun _=>false):=(Padding.clean_iff z).mp clean
      refine ⟨.inl (),Subtype.ext ?_⟩
      exact zero_assign.trans eq.symm
    | true=>
      have yes:b (old z)=true:=by simpa only [accept,flag,if_true] using hz
      refine ⟨.inr (free z,⟨old z,yes⟩),Subtype.ext ?_⟩
      have h:=reconstruct z
      rw [flag] at h
      exact h

theorem counted (b:(Fin n→Bool)→Bool):
    Nat.card {z:Fin (n+2)→Bool//accept b z=true}=2*Nat.card {x:Fin n→Bool//b x=true}+1:=by
  rw [←Nat.card_congr (models b),Nat.card_sum,Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_unit,Fintype.card_bool]
  omega

end Paper7.DegreeThreeHamiltonian.OddVerifier
#print axioms Paper7.DegreeThreeHamiltonian.OddVerifier.counted
