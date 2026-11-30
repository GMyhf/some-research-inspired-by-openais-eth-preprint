import Paper7.FourCloneMomentColumns
import Paper7.FourCloneMomentDecode
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Exact recovery from the physically acquired order list. A pin's
local partition function is one and the numerator is its sign. All
other public contributions are accumulated with the same
division-free products as the original read. -/
noncomputable section
namespace Paper7.FourCloneMoment
open scoped BigOperators
variable {V Y:Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
variable {A:V→Type} [∀v,Fintype (A v)] (w:(v:V)→A v→ℤ) (owner:Y→V) (value:(y:Y)→A (owner y)→ℤ)
variable (index:Y→ℕ) (pins:Finset Y)
def publicPart (b:ℕ):ℤ:=∑y∈Finset.univ\pins,(index y:ℤ)^b*Columns.marked w (owner y) (value y)
def readout (b:ℕ):ℤ:=∑x:(v:V)→A v,(∏v,w v (x v))*∑y,(index y:ℤ)^b*value y (x (owner y))

theorem subtract (σ:Y→Bool) (unit:∀y∈pins,Columns.mass w (owner y)=1)
    (scalar:∀y∈pins,Columns.numerator w (owner y) (value y)=bit (σ y)) (b:ℕ):
    readout w owner value index b=publicPart w owner value index pins b+
      (∏v,Columns.mass w v)*∑y∈pins,bit (σ y)*(index y:ℤ)^b:=by
  classical
  rw [readout,Columns.moment,publicPart]
  let f:=fun y:Y=>(index y:ℤ)^b*Columns.marked w (owner y) (value y)
  rw [←Finset.sum_sdiff (f:=f) (Finset.subset_univ pins),Finset.mul_sum]
  apply congrArg₂ (·+·) rfl
  apply Finset.sum_congr rfl;intro y taken
  have z: (∏v,Columns.mass w v)=∏v∈Finset.univ.erase (owner y),Columns.mass w v:=by
    rw [←Finset.mul_prod_erase Finset.univ (Columns.mass w) (Finset.mem_univ (owner y)),unit y taken,one_mul]
  simp only [f,Columns.marked,scalar y taken,z];ring

def enumerate (u:Finset Y):Fin u.card≃u:=(Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
def coordinates (j:Fin pins.card):ℕ:=index (enumerate pins j)
theorem decoded (σ:Y→Bool) (ord:Function.Injective (fun y:pins=>index y.val))
    (unit:∀y∈pins,Columns.mass w (owner y)=1) (scalar:∀y∈pins,Columns.numerator w (owner y) (value y)=bit (σ y))
    (z:(∏v,Columns.mass w v)≠0) (i:Fin pins.card):
    recover (coordinates index pins) (fun b=>publicPart w owner value index pins b.val)
      (fun b=>readout w owner value index b.val) i=σ (enumerate pins i):=by
  classical
  let sign:=fun j:Fin pins.card=>σ (enumerate pins j)
  let base:=∏v,Columns.mass w v
  let back:=fun b:Fin pins.card=>publicPart w owner value index pins b.val
  have values(b:Fin pins.card):readout w owner value index b.val=
      raw (coordinates index pins) base back (fun j=>bit (sign j)) b:=by
    rw [subtract w owner value index pins σ unit scalar,raw,integerMoments]
    congr 2
    rw [←Finset.sum_attach]
    exact ((enumerate pins).sum_comp (fun y:pins=>bit (σ y.val)*(index y.val:ℤ)^b.val)).symm
  simp_rw [values]
  exact congrFun (decode (coordinates index pins) (ord.comp (enumerate pins).injective) base z back sign) i
end Paper7.FourCloneMoment
#print axioms Paper7.FourCloneMoment.decoded
