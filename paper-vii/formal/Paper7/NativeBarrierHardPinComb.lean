import Paper7.NativeBarrierHardPinFormula
import Paper7.AlgebraSubdivision
import Paper7.CNFPortArity

/-! One source equality tree for each possible number of clause ports.
The interior chain joins consecutive trivalent vertices. External ports
zero and the last supply the two ends and each middle port meets one node. -/
namespace Paper7.NativeHardPins.Comb
open scoped BigOperators

def nodes:ℕ→ℕ
  | 0=>0
  | 1=>1
  | 2=>1
  | k+3=>k+1

def external : (d:ℕ)→Fin d→Fin (nodes d)
  | 0,i=>i.elim0
  | 1,_=>(0:Fin 1)
  | 2,_=>(0:Fin 1)
  | k+3,i=>⟨min (i.val-1) k,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩
def parent : (d:ℕ)→Fin (d-3)→Fin (nodes d)
  | 0,i=>i.elim0
  | 1,i=>i.elim0
  | 2,i=>i.elim0
  | _+3,i=>i.castSucc
def child : (d:ℕ)→Fin (d-3)→Fin (nodes d)
  | 0,i=>i.elim0
  | 1,i=>i.elim0
  | 2,i=>i.elim0
  | _+3,i=>i.succ

abbrev Edge (d:ℕ):=Fin d ⊕ Fin (d-3)
def attached (d:ℕ) (q:Fin (nodes d)) : Edge d→Prop
  | .inl i=>external d i=q
  | .inr j=>parent d j=q ∨ child d j=q

def EqualAt (d:ℕ) (q:Fin (nodes d)) (s:Edge d→Bool):Prop:=
  ∀a,attached d q a → ∀b,attached d q b → s a=s b
def Common (s:α→Bool):Prop:=∃b,∀i,s i=b
def middle (q:Fin (k+1)):Fin (k+3):=⟨q.val+1,by omega⟩

theorem middle_at (q:Fin (k+1)):external (k+3) (middle q)=q:=by
  apply Fin.ext;change min (q.val+1-1) k=q.val;rw [Nat.add_sub_cancel,Nat.min_eq_left (Nat.le_of_lt_succ q.isLt)]

theorem first_at:external (k+3) 0=(0:Fin (k+1)):=by apply Fin.ext;simp [external]
theorem last_at:external (k+3) (Fin.last (k+2))=Fin.last k:=by apply Fin.ext;simp [external]

theorem consecutive (f:Fin (k+1)→Bool) (h:∀j:Fin k,f j.castSucc=f j.succ):
    ∀i:Fin (k+1),f i=f 0:=by
  intro i;induction i using Fin.induction with
  | zero=>rfl
  | succ j ih=>exact (h j).symm.trans ih

theorem trivalent (s:Edge (k+3)→Bool) (local_:∀q,EqualAt (k+3) q s):
    ∀i,s i=s (.inl 0):=by
  let v:=fun q:Fin (k+1)=>s (.inl (middle q))
  have m (q:Fin (k+1)):attached (k+3) q (.inl (middle q)):=middle_at q
  have next_ (j:Fin k):v j.castSucc=v j.succ:=
    (local_ j.castSucc _ (m _) (.inr j) (Or.inl rfl)).trans (local_ j.succ (.inr j) (Or.inr rfl) _ (m _))
  have root:v 0=s (.inl 0):=local_ (0:Fin (k+1)) _ (m _) (.inl 0) first_at
  have each (q:Fin (k+1)):v q=s (.inl 0):=(consecutive v next_ q).trans root
  intro i;cases i with
  | inl i=>let q:=external (k+3) i;exact (local_ q (.inl i) rfl _ (m q)).trans (each q)
  | inr j=>exact (local_ (j.castSucc:Fin (k+1)) (.inr j) (Or.inl rfl) _ (m _)).trans (each _)

theorem equal_iff (d:ℕ) (s:Edge d→Bool):(∀q,EqualAt d q s) ↔ Common s:=by
  constructor
  · intro h;match d with
    | 0=>exact ⟨false,fun i=>by cases i with|inl i=>exact i.elim0|inr j=>exact j.elim0⟩
    | 1=>exact ⟨s (.inl 0),fun i=>by cases i with|inl i=>exact h (0:Fin 1) (.inl i) rfl (.inl 0) rfl|inr j=>exact j.elim0⟩
    | 2=>exact ⟨s (.inl 0),fun i=>by cases i with|inl i=>exact h (0:Fin 1) (.inl i) rfl (.inl 0) rfl|inr j=>exact j.elim0⟩
    | k+3=>exact ⟨s (.inl 0),trivalent s h⟩
  · rintro ⟨b,h⟩ q i _ j _;exact (h i).trans (h j).symm

theorem pin (i:Fin d) (b:Bool) (s:Edge d→Bool):
    ((∀q,EqualAt d q s) ∧ s (.inl i)=b) ↔ ∀j,s j=b:=by
  rw [equal_iff];constructor
  · rintro ⟨⟨a,h⟩,hi⟩ j;exact (h j).trans ((h (.inl i)).symm.trans hi)
  · intro h;exact ⟨⟨b,h⟩,h _⟩

theorem nodes_small (d:ℕ):nodes d≤d:=by match d with|0|1|2=>decide|k+3=>change k+1≤k+3;omega

end Paper7.NativeHardPins.Comb
#print axioms Paper7.NativeHardPins.Comb.pin

