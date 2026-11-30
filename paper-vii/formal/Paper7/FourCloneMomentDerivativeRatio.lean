import Paper7.FourCloneMomentDerivativeVertex
import Paper7.FourCloneMomentNatural
import Paper7.FourCloneMomentFirstPorts

/-! When at most one leg of the original subdivision sees a matched
column, its differentiated factor divided by the original factor is
an affine function of just those physical routed bits. This gives a
bounded-marginal evaluator and a signed proof for every target row. -/
noncomputable section
namespace Paper7.FourCloneMoment.DerivativeVertex
open CNF NativeNetwork PermissionUniversalVertex PermissionUniversalSoft
open scoped BigOperators Classical
def fraction (c:ℚ):ℚ:=-c/(1-c)
def digit (b:Bool):ℚ:=if b then 1 else 0
def correction (c:ℚ) (marked other:Bool):ℚ:=-1+fraction c*(digit marked-digit other)
theorem fraction_bounds (c:ℚ) (negative:c<0):0<fraction c ∧ fraction c<1:=by
  have p:0<1-c:=by linarith
  exact ⟨div_pos (by linarith) p,(div_lt_one p).mpr (by linarith)⟩
theorem correction_neg (c:ℚ) (negative:c<0) (u v:Bool):correction c u v<0:=by
  have cap:=fraction_bounds c negative;cases u <;>cases v <;>simp [correction,digit] <;>linarith
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool)
theorem local_ratio (v:Literal G) (j:Bool) (c:ℚ) (neg:c<0) (f:Wire G→Bool)
    (exclusive:f (v,false)=false ∨ f (v,true)=false):
    sumRow (N:=network G reg ℚ σ) v (marked G c f (v,j))=
      table (N:=network G reg ℚ σ) v c (fun e=>f e.val)*correction c (f (v,j)) (f (v,!j)):=by
  rw [on_target,rowTable G reg σ v c _ exclusive,←(leg (R:=ℚ) G reg σ v).prod_comp,Fintype.prod_bool]
  have p:1-c≠0:=by linarith
  change -1+2*(if f (v,!j) then c else 0)=Routing.unary c (f (v,true))*Routing.unary c (f (v,false))*_
  cases j <;> cases a:f (v,false) <;>cases b:f (v,true) <;>simp_all [Routing.unary,correction,fraction,digit] <;>field_simp <;>ring
variable {a B d r:ℕ} (F:Packing (network G reg ℚ σ) a B) (O:Ownership F d r)
theorem product_ratio (g:Fin r) (x:Vert F O g) (j:Bool) (c:ℚ) (neg:c<0) (f:Wire G→Bool)
    (exclusive:f (x.val,false)=false ∨ f (x.val,true)=false):
    (∏v:Vert F O g,sumRow (N:=network G reg ℚ σ) v.val (marked G c f (x.val,j)))=
      (∏v:Vert F O g,table (N:=network G reg ℚ σ) v.val c (fun e=>f e.val))*
        correction c (f (x.val,j)) (f (x.val,!j)):=by
  rw [←Finset.mul_prod_erase Finset.univ (fun v:Vert F O g=>sumRow (N:=network G reg ℚ σ) v.val (marked G c f (x.val,j))) (Finset.mem_univ x),
    ←Finset.mul_prod_erase Finset.univ (fun v:Vert F O g=>table (N:=network G reg ℚ σ) v.val c (fun e=>f e.val)) (Finset.mem_univ x),
    local_ratio G reg σ x.val j c neg f exclusive]
  have rest:(∏v∈Finset.univ.erase x,sumRow (N:=network G reg ℚ σ) v.val (marked G c f (x.val,j)))=
      ∏v∈Finset.univ.erase x,table (N:=network G reg ℚ σ) v.val c (fun e=>f e.val):=by
    apply Finset.prod_congr rfl;intro v h
    exact unchanged G reg σ x.val v.val (fun eq_=>((Finset.mem_erase.mp h).1 (Subtype.ext eq_.symm))) j c f
  rw [rest];ring
theorem bounded_sum {I:Type} [Fintype I] (w:I→ℚ) (p q:I→Bool) (c:ℚ):
    (∑i,w i*correction c (p i) (q i))= -(∑i,w i)+fraction c*((∑i,w i*digit (p i))-(∑i,w i*digit (q i))):=by
  rw [←Finset.sum_neg_distrib,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;unfold correction;ring
theorem sum_negative {I:Type} [Fintype I] (w:I→ℚ) (nonneg:∀i,0≤w i) (pos:0<∑i,w i)
    (p q:I→Bool) (c:ℚ) (neg:c<0):(∑i,w i*correction c (p i) (q i))<0:=by
  obtain ⟨i,_,hi⟩:=Finset.sum_pos_iff_of_nonneg (fun i _=>nonneg i) |>.mp pos
  apply Finset.sum_neg' (fun j _=>mul_nonpos_of_nonneg_of_nonpos (nonneg _) (correction_neg c neg _ _).le)
  exact ⟨i,Finset.mem_univ i,mul_neg_of_pos_of_neg hi (correction_neg c neg _ _)⟩
end Paper7.FourCloneMoment.DerivativeVertex
#print axioms Paper7.FourCloneMoment.DerivativeVertex.product_ratio
#print axioms Paper7.FourCloneMoment.DerivativeVertex.sum_negative
