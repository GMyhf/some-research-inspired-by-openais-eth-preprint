import Paper7.FourCloneMomentLocalLaw
import Paper7.FourCloneMomentCNF
import Paper7.AlgebraSourceSeating

/-! Old pin vertices use exactly one label per exterior matching key;
each subdivision and private clone use the two dependent private
symbols. The rest of the zero-coordinate labels and every remaining
coordinate are read from their own independent physical vertex.
The sign word does not occur in this construction. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open Symbols CNF LocalLaw
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V))
abbrev Site:=(Literal G)⊕(Column G)
abbrev Key (K:Type):=(Site G)⊕(V⊕K)
abbrev Head:=S×(Dice.Offset×(S×Dice.Offset))
abbrev Tape (k:ℕ):=(Fin k→S)×Head
inductive Kind (N V:Type)
  | plain (n:N)
  | exterior (v:V)
  | subdivision (v:V)
  | privateClone (v:V)
def role:Site G→Kind (Site G) V
  | .inl (.inl v)=>.subdivision v
  | .inr (.inr (.inl v))=>.exterior v
  | .inr (.inl (v,i))=>if i=0 then .privateClone v else .plain (.inr (.inl (v,i)))
  | q=>.plain q
variable (key:V→K)
def dice (H:Key G K→Head) (v:V):Head:=( (H (.inr (.inr (key v)))).1,(H (.inr (.inl v))).2 )
def sample (H:Key G K→Head):Kind (Site G) V→S
  | .plain n=>(H (.inl n)).1
  | .exterior v=>(dice G key H v).1
  | .subdivision v=>let z:=dice G key H v;Dice.row z.1 z.2.1
  | .privateClone v=>let z:=dice G key H v;Dice.clone (Dice.row z.1 z.2.1) z.2.2.1 z.2.2.2
def label {k:ℕ} (data:Key G K→Tape k) (n:Site G):Fin (k+1)→S:=
  Fin.cases (sample G key (fun j=>(data j).2) (role G n)) (data (.inl n)).1
def wire {k:ℕ} (regular:∀v,GraphCutMoments.degree G v=3) (data:Key G K→Tape k) (e:Wire G):SourceSeats.Cell (k+1) 64:=
  (label G key data (.inl e.1),label G key data (.inr (owner G regular e)))
omit [Fintype V] [DecidableEq V] in
theorem tied {k:ℕ} (data:Key G K→Tape k) (v w:V) (share:key v=key w):
    label G key data (.inr (.inr (.inl v))) 0=label G key data (.inr (.inr (.inl w))) 0:=by
  simp [label,role,sample,dice,share]
omit [Fintype V] in
theorem unequal {k:ℕ} (regular:∀v,GraphCutMoments.degree G v=3) (data:Key G K→Tape k) (v:V):
    (wire G key regular data (pin G v,true)).1 0≠(wire G key regular data (pin G v,true)).2 0:=
  Dice.forbidden _ _
def support [DecidableEq K]:Kind (Site G) V→Finset (Key G K)
  | .plain n=>{.inl n}
  | .exterior v=>{.inr (.inr (key v))}
  | .subdivision v|.privateClone v=>{.inr (.inr (key v)),.inr (.inl v)}
omit [Fintype V] in
theorem sample_sees [DecidableEq K] (j:Kind (Site G) V):
    Sees (support G key j) (fun H:Key G K→Head=>sample G key H j):=by
  intro x y same;cases j with
  | plain n=>exact congrArg Prod.fst (same _ (by simp [support]))
  | exterior v=>
    change (x (.inr (.inr (key v)))).1=(y (.inr (.inr (key v)))).1
    exact congrArg (fun q:Head=>q.1) (same (.inr (.inr (key v))) (by simp [support]))
  | subdivision v|privateClone v=>
    have a:=same _ (show Sum.inr (Sum.inr (key v))∈({Sum.inr (Sum.inr (key v)),Sum.inr (Sum.inl v)}:Finset (Key G K)) by simp)
    have h:=same _ (show Sum.inr (Sum.inl v)∈({Sum.inr (Sum.inr (key v)),Sum.inr (Sum.inl v)}:Finset (Key G K)) by simp)
    simp only [sample,dice,a,h]
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.tied
#print axioms Paper7.FourCloneMoment.Label.unequal
