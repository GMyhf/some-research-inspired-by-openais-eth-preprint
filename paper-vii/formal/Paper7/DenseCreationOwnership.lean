import Paper7.DenseCreationArchive

/-! Numbered immutable input incidences, genuine Boolean terminal
functions, and the packet index of the same physical edge. -/
noncomputable section
namespace Paper7.DenseCreation.SideInput
open DenseMarginalFile NativeDfsLeaf.RingFiles ProductContraction CreatedFactors
open FinitePrecision
open scoped BigOperators

def bit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun j := decide (j.val=1)
  left_inv b := by cases b <;> rfl
  right_inv j := by fin_cases j <;> rfl

variable {E : Type} (u : SideInput) (ports : E ≃ Fin u.m)
def owner (e : E) := u.side.owner (ports e)
def fiber (v : Fin u.side.vertices) : Ports (u.owner ports) v ≃ Ports u.side.owner v :=
  Equiv.subtypeEquiv ports (fun _ => Iff.rfl)
def colorings (v : Fin u.side.vertices) : (Ports (u.owner ports) v → Bool) ≃ (Ports u.side.owner v → Fin 2) :=
  (u.fiber ports v).arrowCongr bit

def tables : Tables (u.owner ports) Bool (Word u.p) := fun v x => (u.side.tables v (u.colorings ports v x) : Word u.p)

theorem canonical (v : Fin u.side.vertices) (x : Ports (u.owner ports) v → Bool) :
    normalize u.b (u.tables ports v) x = u.normalized.side.tables v (u.colorings ports v x) := by
  let z := u.side.tables v (u.colorings ports v x)
  change (↑((z:Word u.p).val/2^u.b):ℤ) = ((↑(z:Word u.p).val):ℤ)/(2:ℤ)^u.b
  rw [Int.natCast_ediv,Nat.cast_pow,Nat.cast_ofNat]

variable [Fintype E] [DecidableEq E]
theorem sum_eq (v : Fin u.side.vertices) : total (normalize u.b (u.tables ports v))=u.total_ v := by
  simp only [total_,total,canonical]
  exact (u.colorings ports v).sum_comp (u.normalized.side.tables v)

theorem marginal_eq (e : E) (h : Bool) : port (u.owner ports) (u.tables ports) u.b e h = u.unary (ports e) (bit h) := by
  let v := u.owner ports e
  let i : Ports (u.owner ports) v := ⟨e,rfl⟩
  let j : Ports u.side.owner v := ⟨ports e,rfl⟩
  let f := fun x : Ports u.side.owner v → Fin 2 => if x j=bit h then u.normalized.side.tables v x else 0
  change (∑ x,if x i=h then normalize u.b (u.tables ports v) x else 0) = ∑ y,f y
  rw [← (u.colorings ports v).sum_comp f]
  apply Finset.sum_congr rfl
  intro x _
  have id_ : (u.fiber ports v).symm j = i := Subtype.ext (ports.symm_apply_apply e)
  have lab : (u.colorings ports v x) j=bit (x i) := congrArg (fun k => bit (x k)) id_
  simp only [f,lab,Equiv.apply_eq_iff_eq,canonical]

theorem scalar_eq (s w : ℕ) (valid : ∀v,Valid u.b (u.tables ports v)) :
    (u.sideWeight w : Element s w 1)=sideScalar (u.owner ports) (u.tables ports) u.b := by
  unfold sideWeight sideScalar
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro v _
  have odd := (valid v).odd
  rw [sum_eq] at odd
  have cnt : Fintype.card (Ports (u.owner ports) v)=u.side.arity v :=
    (Fintype.card_congr ((u.fiber ports v).trans (u.side.coord v))).trans (Fintype.card_fin _)
  simp only [vertexWeight,CreatedFactors.scalar,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,sum_eq,cnt,reciprocal s w _ odd]

end Paper7.DenseCreation.SideInput
#print axioms Paper7.DenseCreation.SideInput.marginal_eq
#print axioms Paper7.DenseCreation.SideInput.scalar_eq
