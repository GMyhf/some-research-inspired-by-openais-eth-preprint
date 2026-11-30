import Paper7.FinitePrecisionLateKernel
import Paper7.FinitePrecisionAffinePair
import Paper7.FiniteArithmeticMap

/-! Two homogeneous-input consumers of the shared contraction numerator
and denominator. Both are actual straight-line register programs. -/

namespace Paper7.ProductContraction

open SharedCircuit ArithmeticCompilation TreeDescent RadixGrid
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]

structure BlendDag (R : Type*) where
  n : ℕ
  body : Program (ArithGate Bool R) n
  num : Fin n
  scalar : Fin n
  diff : Fin n
  sum : Fin n
  power : Fin n

def startBlend (c : R) : BlendDag R where
  n := 6
  body := .push (.push (.push (.push (.push (.push .empty (.input false)) (.input true))
    (.constant c)) (.sub 0 1)) (.constant 0)) (.constant 1)
  num := 5
  scalar := 3
  diff := 2
  sum := 1
  power := 0

def nextBlend (g : BlendDag R) : BlendDag R where
  n := g.n+3
  body := .push (.push (.push g.body (.mul g.diff g.sum)) (.add g.power.succ 0))
    (.mul g.scalar.succ.succ g.power.succ.succ)
  num := g.num.succ.succ.succ
  scalar := g.scalar.succ.succ.succ
  diff := g.diff.succ.succ.succ
  sum := 1
  power := 0

def foldBlend (c : R) : ℕ→BlendDag R
  | 0 => startBlend c
  | n+1 => nextBlend (foldBlend c n)

theorem foldBlend_length (c : R) (r : ℕ) : (foldBlend c r).n=6+3*r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [foldBlend,nextBlend,ih];omega

theorem foldBlend_values (f : R→+*S) (c : R) (r : ℕ) (x : Bool→S) :
    let g := foldBlend c r
    let w := (g.body.mapConstants f).values x
    w g.num=x false ∧ w g.scalar=f c ∧ w g.diff=f c-x true ∧
      w g.sum=(blend (f c) (x true) r).1 ∧ w g.power=(blend (f c) (x true) r).2 := by
  induction r with
  | zero =>
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    · exact map_zero f
    · exact map_one f
  | succ r ih =>
    obtain ⟨hn,hc,hd,hs,hp⟩ := ih
    refine ⟨hn,hc,hd,?_,?_⟩
    · exact congrArg₂ (·+·) hp (congrArg₂ (·*·) hd hs)
    · exact congrArg₂ (·*·) hc hp

def lateConsumer (c : R) (r : ℕ) : Circuit R Bool Unit :=
  let g := foldBlend c r
  lowerProgram (.push g.body (.mul g.num g.sum)) 0

theorem lateConsumer_cost (c : R) (r : ℕ) : (lateConsumer c r).gates≤14+6*r := by
  have h := lowerProgram_cost (.push (foldBlend c r).body (.mul (foldBlend c r).num (foldBlend c r).sum)) 0
  have hn := foldBlend_length c r
  exact h.trans (by omega)

theorem lateConsumer_values (f : R→+*S) (c : R) (r : ℕ) (x : Bool→S) :
    (lateConsumer c r).evalMap f x ()=x false*(blend (f c) (x true) r).1 := by
  let g := foldBlend c r
  rw [lateConsumer,lowerProgram_values]
  change (g.body.mapConstants f).values x g.num*(g.body.mapConstants f).values x g.sum=_
  obtain ⟨hn,_,_,hs,_⟩ := foldBlend_values f c r x
  rw [hn,hs]

private def unitInputs (R : Type*) : Program (ArithGate Bool R) 3 :=
  .push (.push (.push .empty (.input false)) (.input true)) (.oneMinus 0)

def unitConsumer (R : Type*) [CommRing R] (r : ℕ) : Circuit R Bool Unit :=
  let g := ArithmeticCompilation.geometric (unitInputs R) 0 r
  lowerProgram (.push g.body (.mul (g.old 2) g.sum)) 0

theorem unitConsumer_cost (r : ℕ) : (unitConsumer R r).gates≤12+10*r.size := by
  let g := ArithmeticCompilation.geometric (unitInputs R) 0 r
  have h := lowerProgram_cost (.push g.body (.mul (g.old 2) g.sum)) 0
  have hg := geometric_cost (unitInputs R) 0 r
  change g.length≤_ at hg
  exact h.trans (by omega)

theorem unitConsumer_values (f : R→+*S) (r : ℕ) (x : Bool→S) :
    (unitConsumer R r).evalMap f x ()=x false*ProductContraction.geometric (1-x true) r := by
  let g := ArithmeticCompilation.geometric (unitInputs R) 0 r
  rw [unitConsumer,lowerProgram_values]
  change (g.body.mapConstants f).values x (g.old 2)*(g.body.mapConstants f).values x g.sum=_
  obtain ⟨ho,_,_,_,hs⟩ := geometric_correct f (unitInputs R) 0 r x
  have hN : (g.body.mapConstants f).values x (g.old 2)=x false := ho 2
  have hS : (g.body.mapConstants f).values x g.sum=∑j∈Finset.range r,(1-x true)^j := hs
  rw [hN,hS,geometric_sum]

theorem evaluate_eq_evalMap {I O : Type} (p : Circuit R I O) (x : I→R) :
    FiniteArithmetic.evaluate p x=p.evalMap (RingHom.id R) x := by
  induction p with
  | wiring _ => rfl
  | gate op a z => cases op <;> rfl
  | seq p q hp hq =>
    change FiniteArithmetic.evaluate q (FiniteArithmetic.evaluate p x)=_
    rw [hp,hq];rfl
  | par p q hp hq =>
    change Sum.elim (FiniteArithmetic.evaluate p x) (FiniteArithmetic.evaluate q x)=_
    rw [hp,hq];rfl
  | bundle qs ih =>
    funext i
    exact congrFun (ih i x) ()

#print axioms lateConsumer_cost
#print axioms lateConsumer_values
#print axioms unitConsumer_cost
#print axioms unitConsumer_values

end Paper7.ProductContraction
