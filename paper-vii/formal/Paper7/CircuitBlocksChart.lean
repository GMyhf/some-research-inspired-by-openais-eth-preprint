import Paper7.CircuitBlocksCertificateRun
import Paper7.CircuitBlocksMixed

/-! Recover the sparse constant and singleton input coefficients from
the actual affine chart, including the insertion of selected wire bits. -/

namespace Paper7.CircuitBlocks.Certificate
open QuadraticVerifier SelectedIndex SelectedInterpolation BackdoorCount
open scoped BigOperators

def singles (a : Affine d) : Terms d :=
  scaled a.c [∅]++(List.ofFn (fun i : Fin d => scaled (a.l i) [{i}])).flatten

theorem singles_eval (a : Affine d) (y : X d) : sparseEval (singles a) y=a.eval y := by
  have sum (u v : Terms d) : sparseEval (u++v) y=sparseEval u y+sparseEval v y := by simp [sparseEval]
  have flat (L : List (Terms d)) : sparseEval L.flatten y=(L.map (fun t => sparseEval t y)).sum := by
    induction L with
    | nil => rfl
    | cons u us ih => rw [List.flatten_cons,sum,ih]; rfl
  simp only [singles,sum,flat,List.map_ofFn,List.sum_ofFn,Function.comp_apply,scaled_eval]
  simp [sparseEval,Affine.eval,dot]

def restrictLin (c : Fin n→Bool) : X (k+count c)→ₗ[F] X k where
  toFun y := fun i => y (input c (.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fullChart (c : Fin n→Bool) (chart : X k→ᵃ[F] X w) := chart.comp (restrictLin c).toAffineMap

theorem values_first (c : Fin n→Bool) (y : X (k+count c)) : (Local.values c y).1=restrictLin c y := by
  funext i
  exact bitEquiv.apply_symm_apply _

def chartRow (chart : X d→ᵃ[F] X w) (i : Fin w) :=
  affine (chart 0 i) (fun j => chart.linear (unit j) i)

theorem chart_eval (chart : X d→ᵃ[F] X w) (i : Fin w) (y : X d) :
    (chartRow chart i).eval y=chart y i := by
  have expand : (∑j,y j • unit j)=y := by
    ext t
    simp [unit,Pi.single_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  have linear : chart.linear y i=∑j,y j*chart.linear (unit j) i := by
    calc
      chart.linear y i = chart.linear (∑j,y j • unit j) i := congrArg (fun z => chart.linear z i) expand.symm
      _ = _ := by simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have val := congrFun (chart.map_vadd 0 y) i
  change chart (y+0) i=chart.linear y i+chart 0 i at val
  rw [add_zero,linear] at val
  simpa only [chartRow,Affine.eval,affine_c,affine_l,dot,mul_comm,add_comm] using val.symm

def source (a : Fin p→Bool) (c : Fin n→Bool) (chart : X k→ᵃ[F] X w) : Fin w⊕Fin p→Terms (k+count c)
  | .inl i => singles (chartRow (fullChart c chart) i)
  | .inr i => constantBit (a i)

theorem source_eval (a : Fin p→Bool) (c : Fin n→Bool) (chart : X k→ᵃ[F] X w) (i : Fin w⊕Fin p)
    (y : X (k+count c)) : sparseEval (source a c chart i) y=
    GateRows.bit (Local.inputs a (chart (Local.values c y).1) i) := by
  cases i with
  | inl i =>
    rw [source,singles_eval,chart_eval,values_first]
    exact (bitEquiv.apply_symm_apply _).symm
  | inr i => cases h : a i <;> simp [source,constantBit,h,Local.inputs,sparseEval,GateRows.bit]

def selected (c : Fin n→Bool) (j : Selected.Sel c) : Terms (k+count c) := [{input c (.inr j)}]

theorem selected_eval (c : Fin n→Bool) (j : Selected.Sel c) (y : X (k+count c)) :
    sparseEval (selected c j) y=GateRows.bit ((Local.values c y).2 j) := by
  simp only [selected,sparseEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Finset.prod_singleton]
  exact (bitEquiv.apply_symm_apply _).symm

end Paper7.CircuitBlocks.Certificate
#print axioms Paper7.CircuitBlocks.Certificate.chart_eval
#print axioms Paper7.CircuitBlocks.Certificate.source_eval
