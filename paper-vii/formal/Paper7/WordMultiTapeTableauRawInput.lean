import Paper7.WordMultiTapeTableauUpdate

/-! Standard binary input has the data on track zero and the occupied
marker on track one of tape zero. All heads begin at the true origin.
The compiler starts from exactly the original bits. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau
open BooleanTree CounterCode.Stmt.Emitter

def binaryStart (control : Fin q→Bool) (k n : ℕ) : Start n n q k 2:=
  ⟨control,fun _=>false,fun j i h=>if j.val=0 then if h.val=0 then .inl i else .inr true else .inr false⟩

def interval (lo n i : Term d) (yes : Formula d) : Formula d:=
  .branch (lo.minus i) (.constant 0) (.branch ((i.plus (.constant 1)).minus (lo.plus n)) (.constant 0) yes (.fixed false)) (.fixed false)

theorem interval_value (lo n i : Term d) (yes : Formula d) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (interval lo n i yes).value v m=(if lo.eval v ≤ i.eval v ∧ i.eval v < lo.eval v+n.eval v then yes.value v m else false):=by
  simp only [interval,branch_value,Term.minus,Term.plus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le,Nat.succ_le_iff]
  split_ifs <;> first | rfl | (exfalso;omega)

def inputLane (n T idx : Term d) : Lane k 2→Formula d
  | .inl _=>.branch idx T (.fixed true) (.fixed false)
  | .inr (j,h)=>if j.val=0 then interval T n idx (if h.val=0 then .bit (idx.minus T) else .fixed true) else .fixed false

theorem input_value (control : Fin q→Bool) (n T idx : Term d) (v : Fin d→ℕ) (W : ℕ) (i : Fin W)
    (at_ : idx.eval v=i.val) (l : Lane k 2) (bits : Fin (n.eval v)→Bool) (m : ℤ→Bool)
    (raw : ∀j,m (j.val:ℕ)=bits j) :
    (inputLane n T idx l).value v m=pin (-(T.eval v:ℤ)) (initial (binaryStart control k (n.eval v)) bits) (.inr (l,i)):=by
  rcases l with j|⟨j,h⟩
  · rw [inputLane,branch_value,at_]
    change (if i.val=T.eval v then true else false)=decide (0= -(T.eval v:ℤ)+(i.val:ℤ))
    split_ifs <;> simp_all; omega
  · by_cases tape : j.val=0
    · simp only [inputLane,if_pos tape,interval_value,at_,pin,initial]
      let z:= -(T.eval v:ℤ)+(i.val:ℤ)
      have pos : position (-(T.eval v:ℤ)) i=z:=rfl
      by_cases left:T.eval v ≤ i.val
      · have inz : 0 ≤ z:=by dsimp [z];omega
        have cv : z.toNat=i.val-T.eval v:=by dsimp [z];omega
        by_cases right:i.val < T.eval v+n.eval v
        · have is_ : z.toNat < n.eval v:=by omega
          let inputIndex : Fin (n.eval v):=⟨z.toNat,is_⟩
          rw [if_pos ⟨left,right⟩,pos]
          simp only [initialCell,if_neg (by omega : ¬z < 0),dif_pos is_,binaryStart,if_pos tape]
          by_cases data:h.val=0
          · rw [if_pos data,if_pos data,bit_value]
            change m (idx.eval v-T.eval v:ℕ)=bits inputIndex
            rw [at_,←cv];exact raw inputIndex
          · simp [data,seedValue,Formula.value,Formula.tree,Expr.value]
        · have out_ : ¬z.toNat < n.eval v:=by omega
          simp [right,pos,initialCell,show ¬z < 0 from by omega,out_,binaryStart,seedValue]
      · have neg : z < 0:=by dsimp [z];omega
        simp [left,pos,initialCell,neg,binaryStart,seedValue]
    · simp only [inputLane,if_neg tape,pin,initial,initialCell,binaryStart,Formula.value,Formula.tree,Expr.value]
      split <;> (try split) <;> simp [seedValue]

theorem input_safe (n T idx : Term d) (v : Fin d→ℕ) (l : Lane k 2) :
    (inputLane n T idx l).safe v (n.eval v):=by
  rcases l with j|⟨j,h⟩
  · exact branch_safe _ _ _ _ _ _ trivial trivial
  · simp only [inputLane];split
    · simp only [interval,Formula.safe,Formula.tree,Term.minus,Term.plus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le]
      split <;> (try split) <;> (try split) <;> first | trivial | (change idx.eval v-T.eval v < n.eval v;omega)
    · trivial

end Paper7.WordSimulation.MultiTape.UniformTableau
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.input_value
