import Paper7.DenseCheckerboardRoot
import Paper7.DenseSpecifiedNativeChild
import Paper7.DenseSourceContraction

/-! Creation-time validity is transported along the genuine incidence
bijection, preserving the integer entry before every change of precision. -/
noncomputable section
namespace Paper7.DenseGridPrice.Indexed
open DenseCreation DenseMarginalFile DenseBinarySource ProductContraction CreatedFactors FinitePrecision
open scoped BigOperators
variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
theorem renamed {p b:ℕ} (e:I≃J) (T:(J→Bool)→Word p) (given:Valid b T):
    Valid b (fun x=>T (fun j=>x (e.symm j))):=by
  let re: (I→Bool)≃(J→Bool):=e.arrowCongr (Equiv.refl _)
  change Valid b (fun x=>T (re x))
  refine ⟨fun x=>given.divisible (re x),?_,?_⟩
  · obtain ⟨c,f,fit⟩:=given.simple
    refine ⟨c,fun i h=>f (e i) h,fun x=>?_⟩
    change (normalize b T (re x):ℚ)=_
    trans c*∏j,f j (re x j)
    · exact fit (re x)
    apply congrArg (c*·)
    exact (e.prod_comp (fun j=>f j (re x j))).symm.trans (Finset.prod_congr rfl (fun i _=>by simp [re]))
  · have eq_:total (normalize b (fun x=>T (re x)))=total (normalize b T):=re.sum_comp (normalize b T)
    exact eq_ ▸ given.odd
variable {E V:Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] (f:E→V) {p b:ℕ}
  (hp:0<p) (T:Raw f Bool→Word p)
theorem admitted (good:∀v,Valid b (fun y=>T ⟨v,y⟩)) (v:Fin (Fintype.card V)):
    Valid b ((input f T b hp).tables (Equiv.refl _) v):=by
  have eq_:(input f T b hp).tables (Equiv.refl _) v=
    fun y=>T ⟨vertex.symm v,fun j=>y ((ports f v).symm j)⟩:=funext (native f T b hp v)
  rw [eq_];exact renamed (ports f v) _ (good _)
namespace GridInput
open Physical
def valid (z:GridInput):Prop:=(∀v,Valid z.b (fun y=>z.T (.inl ⟨v,y⟩))) ∧ ∀v,Valid z.b (fun y=>z.T (.inr ⟨v,y⟩))
private theorem inhabited {n w:ℕ} {V:Type} [Fintype V] [DecidableEq V] (f:Grid.Edge n→V) (v:Fin (Fintype.card V))
    (step:0<w) (each:∀v,Nonempty (Ports f v)):
    0<Fintype.card (Ports (owner (copies w f)) v):=by
  change 0<count _ v
  rw [arity,DenseBinarySource.arity]
  exact Nat.mul_pos step (Fintype.card_pos_iff.mpr (each _))
theorem promises (z:GridInput) (data:z.valid):
    (∀v,Valid z.b (z.L.tables (Equiv.refl _) v)) ∧ (∀v,0<Fintype.card (Ports z.L.side.owner v)) ∧
    (∀v,Valid z.b (z.R.tables (Equiv.refl _) v)) ∧ (∀v,0<Fintype.card (Ports z.R.side.owner v)):=by
  exact ⟨admitted _ z.pp _ data.1,fun v=>inhabited _ v z.live.1 (Checkerboard.left_live z.live.2.1),
    admitted _ z.pp _ data.2,fun v=>inhabited _ v z.live.1 (Checkerboard.right_live z.live.2.1)⟩
end GridInput
end Paper7.DenseGridPrice.Indexed
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.promises
