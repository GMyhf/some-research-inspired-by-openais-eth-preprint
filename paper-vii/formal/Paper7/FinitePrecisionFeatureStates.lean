import Paper7.FinitePrecisionFeatureAxes
import Paper7.FeatureOneHot

/-! Heterogeneous numerical state alphabets are packed into Fin D without
a global added tag. A routed transition executes the given ordinary
primitive on decoded states, including repeated/shared registers. -/

namespace Paper7.FeaturePadding

open SharedCircuit TreeDescent FiniteArithmetic
open scoped BigOperators

variable {B R : Type}

noncomputable def pack (a : Axis) (D : ℕ) (h : 0<D) (z : a.carrier) : Fin D :=
  ⟨(Fintype.equivFin a.carrier z).val % D,Nat.mod_lt _ h⟩

noncomputable def unpack (a : Axis) {D : ℕ} (z : Fin D) : Option a.carrier :=
  if h : z.val<a.size then some ((Fintype.equivFin a.carrier).symm ⟨z,h⟩) else none

theorem unpack_pack (a : Axis) (D : ℕ) (h : 0<D) (ha : a.size≤D) (z : a.carrier) :
    unpack a (pack a D h z)=some z := by
  have hz := (Fintype.equivFin a.carrier z).isLt
  simp [unpack,pack,Nat.mod_eq_of_lt (lt_of_lt_of_le hz ha),Axis.size,hz]

inductive StateGate (B : Type) {n : ℕ} (a : Fin n→Axis) (m : Axis) where
  | constant (z : m.carrier)
  | input (i : B) (f : Bool→m.carrier)
  | binary (i j : Fin n) (h : (a i).carrier→(a j).carrier→m.carrier)

def StateGate.value {n : ℕ} {a : Fin n→Axis} {m : Axis} (x : B→Bool) (g : StateGate B a m)
    (old : (i:Fin n)→(a i).carrier) : m.carrier :=
  match g with
  | .constant z => z
  | .input i f => f (x i)
  | .binary i j f => f (old i) (old j)

noncomputable def StateGate.packed (D : ℕ) (hD : 0<D) {n : ℕ} {a : Fin n→Axis} {m : Axis} :
    StateGate B a m→FeatureOneHot.Gate B (Fin D) n
  | .constant z => .constant (pack m D hD z)
  | .input i f => .input i (fun b=>pack m D hD (f b))
  | .binary i j f => .binary i j (fun u v=>match unpack (a i) u, unpack (a j) v with
    | some x,some y => pack m D hD (f x y)
    | _,_ => ⟨0,hD⟩)

inductive StateDag (B : Type) : {n : ℕ}→(Fin n→Axis)→Type 1 where
  | empty : StateDag B (n:=0) Fin.elim0
  | push {n : ℕ} {a : Fin n→Axis} (p : StateDag B a) (m : Axis) (g : StateGate B a m) :
      StateDag B (Fin.cases m a)

def StateDag.values (x : B→Bool) : {n : ℕ}→{a : Fin n→Axis}→StateDag B a→(i:Fin n)→(a i).carrier
  | _,_,.empty => fun i=>i.elim0
  | _,_,.push p _ g => Fin.cases (g.value x (p.values x)) (p.values x)

def StateDag.peak : {n : ℕ}→{a : Fin n→Axis}→StateDag B a→ℕ
  | _,_,.empty => 0
  | _,_,.push p m _ => max m.size p.peak

theorem StateDag.le_peak {n : ℕ} {a : Fin n→Axis} (p : StateDag B a) (i : Fin n) : (a i).size≤p.peak := by
  induction p with
  | empty => exact i.elim0
  | push p m g ih => exact Fin.cases (le_max_left _ _) (fun j=>(ih j).trans (le_max_right _ _)) i

noncomputable def StateDag.packed (D : ℕ) (hD : 0<D) :
    {n : ℕ}→{a : Fin n→Axis}→StateDag B a→Program (FeatureOneHot.Gate B (Fin D)) n
  | _,_,.empty => .empty
  | _,_,.push p _ g => .push (p.packed D hD) (g.packed D hD)

theorem StateDag.packed_values {n : ℕ} {a : Fin n→Axis} (p : StateDag B a) (D : ℕ) (hD : 0<D)
    (hp : p.peak≤D) (x : B→Bool) (i : Fin n) :
    (p.packed D hD).run (FeatureOneHot.Gate.value x) i=pack (a i) D hD (p.values x i) := by
  induction p with
  | empty => exact i.elim0
  | push p m g ih =>
    have hj : p.peak≤D := (le_max_right _ _).trans hp
    have old := funext (fun j=>ih hj j)
    refine Fin.cases ?_ (fun j=>ih hj j) i
    change FeatureOneHot.Gate.value x (g.packed D hD) ((p.packed D hD).run (FeatureOneHot.Gate.value x))=
      pack m D hD (g.value x (p.values x))
    rw [old]
    cases g with
    | constant | input => rfl
    | binary i j f =>
      simp [StateGate.value,StateGate.packed,FeatureOneHot.Gate.value,unpack_pack _ _ hD ((p.le_peak _).trans hj)]

noncomputable def routes {X Y Z : Type} [Fintype X] [Fintype Y] (h : X→Y→Z) : List ((X×Y)×Z) :=
  (Finset.univ : Finset (X×Y)).toList.map (fun xy=>(xy,h xy.1 xy.2))

theorem routes_spec {X Y Z : Type} [Fintype X] [Fintype Y] (h : X→Y→Z) :
    (routes h).length=Fintype.card X*Fintype.card Y ∧
      ∀x y z,((x,y),z)∈routes h ↔ h x y=z := by simp [routes]

theorem StateDag.peak_pos {n : ℕ} {a : Fin n→Axis} (p : StateDag B a) (out : Fin n) : 0<p.peak :=
  lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨p.values (fun _=>false) out⟩) (p.le_peak out)

theorem StateDag.heterogeneous_onehot [Fintype B] [DecidableEq B] [CommSemiring R] {n : ℕ} {a : Fin n→Axis}
    (p : StateDag B a) (out : Fin n) (decode : (a out).carrier→R) :
    let t := p.packed p.peak (p.peak_pos out)
    let final := fun j : Fin p.peak=>(unpack (a out) j).elim 0 decode
    ∃c : Circuit R (B×Bool) Unit,
      c.gates≤16*(n+2)*(Fintype.card B+1)*(p.peak+1)^2*
        2^(FeatureContexts.width (FeatureProgram.erase (FeatureOneHot.decodeProgram t out final))) ∧
      evaluate (circuitMap (MvPolynomial.C : R→+*MvPolynomial (B×Bool) R) c) MvPolynomial.X ()=
        ∑x : B→Bool,(∏i,MvPolynomial.X (i,x i))*MvPolynomial.C (decode (p.values x out)) := by
  let t := p.packed p.peak (p.peak_pos out)
  let final (j : Fin p.peak) := (unpack (a out) j).elim 0 decode
  obtain ⟨c,hc,he⟩ := FeatureOneHot.finite_state_compiler t out final
  refine ⟨c,by simpa using hc,he.trans ?_⟩
  apply Finset.sum_congr rfl
  intro x _
  have hv : final (t.run (FeatureOneHot.Gate.value x) out)=decode (p.values x out) := by
    simp [t,final,p.packed_values _ _ le_rfl x,unpack_pack _ _ _ (p.le_peak out)]
  rw [hv]

#print axioms StateDag.packed_values
#print axioms routes_spec
#print axioms StateDag.heterogeneous_onehot

end Paper7.FeaturePadding
