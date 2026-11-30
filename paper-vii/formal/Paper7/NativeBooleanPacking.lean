import Paper7.NativeBooleanLiterals
import Paper7.FiniteThreshold

/-! The actual arithmetic output word is packed by shared Horner
doubling. Constants remain only zero and one; printing a large integer
constant is unnecessary. Every requested output bit is still an actual
immutable source address. -/

namespace Paper7.NativeBoolean

open WordSimulation.MultiTape NativePrograms

def packRows : ℕ→List ℕ→List Op
  | _,[]=>[]
  | offset,i::is=>[.add 0 0,.add 0 (offset+1+18*i)]++packRows (offset+2) is

def pack (positions : List ℕ) : List Op:=.constant false::packRows 1 positions
def complete (gs : List RelativeSSA.Gate) (positions : List ℕ) : List Op:=compile gs++pack positions

theorem pack_rows_length (offset : ℕ) (positions : List ℕ) :
    (packRows offset positions).length=2*positions.length := by
  induction positions generalizing offset with
  | nil=>rfl
  | cons i is ih=>simp [packRows,ih];omega

theorem complete_length (gs : List RelativeSSA.Gate) (positions : List ℕ) :
    (complete gs positions).length=18*gs.length+1+2*positions.length := by
  simp only [complete,List.length_append,compile_length,pack,List.length_cons,pack_rows_length]
  omega

theorem pack_rows_value {R : Type} [Ring R] (offset : ℕ) (positions : List ℕ) (base s : ℕ→R)
    (tail : ∀i,s (offset+i)=base i) :
    run (packRows offset positions) s 0=
      positions.foldl (fun z i=>z+z+base (18*i)) (s 0) := by
  induction positions generalizing offset s with
  | nil=>rfl
  | cons i is ih=>
    let one : List Op:=[.add 0 0,.add 0 (offset+1+18*i)]
    have next_tail (j : ℕ) : run one s ((offset+2)+j)=base j := by
      have index : (offset+2)+j=one.length+(offset+j) := by change offset+2+j=2+(offset+j);omega
      rw [index,old_value,tail]
    have head : run one s 0=s 0+s 0+base (18*i) := by
      change s 0+s 0+step s (.add 0 0) (offset+1+18*i)=_
      rw [show offset+1+18*i=(offset+18*i)+1 from by omega]
      change s 0+s 0+s (offset+18*i)=_
      rw [tail]
    change run (one++packRows (offset+2) is) s 0=_
    rw [run_append,ih (offset+2) (run one s) next_tail,head]
    rfl

theorem pack_value {R : Type} [Ring R] (positions : List ℕ) (base : ℕ→R) :
    run (pack positions) base 0=positions.foldl (fun z i=>z+z+base (18*i)) 0 := by
  change run (packRows 1 positions) (step base (.constant false)) 0=_
  rw [pack_rows_value 1 positions base _ (fun i=>by rw [Nat.add_comm];rfl)]
  rfl

def number : List Bool→ℕ
  | []=>0
  | b::bs=>2^bs.length*bit b+number bs

theorem fold_number {R : Type} [CommRing R] (bs : List Bool) (z : R) :
    bs.foldl (fun a b=>a+a+bit b) z=(2:R)^bs.length*z+(number bs:R) := by
  induction bs generalizing z with
  | nil=>simp [number]
  | cons b bs ih=>
    rw [List.foldl_cons,ih,List.length_cons,pow_succ,number]
    have cast_bit : ((bit b:ℕ):R)=bit b := by cases b <;> simp [bit]
    push_cast
    rw [cast_bit]
    ring

theorem number_ofFn {n : ℕ} (bs : Fin n→Bool) : number (List.ofFn bs)=FiniteThreshold.number bs := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.ofFn_succ,number,List.length_ofFn,ih]
    cases h:bs 0 <;> simp [bit,FiniteThreshold.number,h]

theorem number_lt (bs : List Bool) : number bs<2^bs.length := by
  induction bs with
  | nil=>decide
  | cons b bs ih=>cases b <;> simp only [number,bit,Bool.false_eq_true,if_false,if_true,Nat.mul_zero,
      Nat.mul_one,Nat.zero_add,List.length_cons,pow_succ] <;> omega

theorem complete_value {I R : Type} [CommRing R] (ports : List I) (gs : List RelativeSSA.Gate)
    (positions : List ℕ) (x : I→Bool) :
    run (complete gs positions) (initial (R:=R) ports x) 0=
      (number (positions.map (fun i=>RelativeSSA.peek (RelativeSSA.eval gs (ports.map x)) i)):R) := by
  rw [complete,run_append,pack_value]
  have each : (fun z i=>z+z+run (compile gs) (initial (R:=R) ports x) (18*i))=
      (fun z i=>z+z+bit (RelativeSSA.peek (RelativeSSA.eval gs (ports.map x)) i)) := by
    funext z i
    rw [literal_value]
  rw [each]
  have h:=fold_number (R:=R) (positions.map (fun i=>RelativeSSA.peek (RelativeSSA.eval gs (ports.map x)) i)) 0
  simpa only [List.foldl_map,mul_zero,zero_add] using h

theorem complete_private {I : Type} (ports : List I) (gs : List RelativeSSA.Gate)
    (positions : List ℕ) (w : ℕ) :
    PrivateProgram (raw (I:=I)) [] w (fun x=>run (complete gs positions) (initial ports x) 0) :=
  run_private raw (complete gs positions) w _ (initial_private ports w) 0

theorem complete_canonical {I : Type} (ports : List I) (gs : List RelativeSSA.Gate)
    (positions : List ℕ) (w : ℕ) (fits : positions.length≤w) (x : I→Bool) :
    (run (complete gs positions) (initial (R:=FinitePrecision.Word w) ports x) 0).val=
      number (positions.map (fun i=>RelativeSSA.peek (RelativeSSA.eval gs (ports.map x)) i)) := by
  rw [complete_value,ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  apply (number_lt _).trans_le
  rw [List.length_map]
  exact Nat.pow_le_pow_right (by decide : 0<2) fits

#print axioms complete_value
#print axioms complete_private
#print axioms complete_canonical

end Paper7.NativeBoolean
