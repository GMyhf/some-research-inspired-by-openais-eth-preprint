import BinaryRadixLoop

namespace SharpETH.GeneralSender.Radix
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open Paper7.CircuitLanguages
open Paper7.ReductionLanguages (Decider)
open DivLoop

def State.digits (s : State) (j : Nat) : List (List Bool) :=
  (List.range j).map (fun i=>BitStream.low s.digit.w
    ((num s.digit.current/s.digit.d.val^i)%s.digit.d.val) [])

theorem keeps_base (s : State) (j : Nat) : (advance s j).digit.d.val=s.digit.d.val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (advance s j).next.digit.d.val=s.digit.d.val
    by_cases h:(advance s j).fuel.isEmpty
    · rw [State.next,if_pos h]; exact ih
    · rw [State.next,if_neg h]; exact ih

theorem exact_prefix (s : State) (j : Nat) (hj : j≤s.fuel.length) :
    num (advance s j).digit.current=num s.digit.current/s.digit.d.val^j ∧
    (advance s j).acc=s.acc++SharpUpper.Canonical.serial (s.digits j) := by
  induction j with
  | zero => simp [advance,State.digits,SharpUpper.Canonical.serial]
  | succ i ih =>
    obtain ⟨q,a⟩ := ih (by omega)
    have h : ¬ (advance s i).fuel.isEmpty = true := by
      intro emp
      have l := congrArg List.length (List.isEmpty_iff.mp emp)
      rw [(trajectory s i).2.2.1] at l
      simp [List.length_drop] at l
      omega
    obtain ⟨quot,rem,_⟩ := numerical_digit (advance s i).digit
    have d := keeps_base s i
    rw [d,q] at quot rem
    have payload :
        (advance s i).payload =
          BitStream.low s.digit.w ((num s.digit.current/s.digit.d.val^i)%s.digit.d.val) [] := by
      unfold State.payload encode
      rw [rem]
      have wd := (DivLoop.trajectory (advance s i).digit.job.init
        ((advance s i).digit.job.digits.length+1)).1
      change (advance s i).digit.job.done.w=(advance s i).digit.w at wd
      rw [wd,(trajectory s i).1]
    change num (advance s i).next.digit.current = _ ∧ (advance s i).next.acc = _
    rw [State.next,if_neg h]
    constructor
    · rw [show num (advance s i).digit.job.done.q = _ from quot]
      rw [Nat.div_div_eq_div_mul,←pow_succ]
    · change (advance s i).acc++pair (advance s i).payload [] = _
      rw [a,payload]
      simp [State.digits,List.range_succ,SharpUpper.Canonical.serial,List.flatMap_append,List.append_assoc]
      rfl

theorem final_digits (s : State) :
    (advance s (s.fuel.length+1)).acc=s.acc++SharpUpper.Canonical.serial (s.digits s.fuel.length) := by
  have f := (trajectory s s.fuel.length).2.2.1
  have h : (advance s s.fuel.length).fuel.isEmpty = true := by simp [f]
  change (advance s s.fuel.length).next.acc = _
  rw [State.next,if_pos h]
  exact (exact_prefix s _ (le_refl _)).2

structure Request where
  digit : Digit
  slots : Nat

def Request.src (x : Request) := pair x.digit.src (tally x.slots)
def Request.init (x : Request) : State := ⟨x.digit,tally x.slots,[]⟩
def Request.out (x : Request) :=
  (advance x.init (x.slots+1)).acc

theorem rank_digit_producer : Computes Request.src Request.out := by
  let a := copy Request.src
  let setup := a.first.both (a.second.both (constant Request.src []))
  let b := setup.computes.then_ (radix_iterations.reindex Request.init)
  apply b.then_
  have r : Prints (fun x : Request=>(advance x.init ((x.init.fuel.length)+1)).file)
       (fun x=>(advance x.init ((x.init.fuel.length)+1)).acc) := (copy _).second.second
  apply r.computes.congr
  intro x
  simp [Request.init,Request.out,tally]

theorem rank_output (x : Request) :
    x.out = SharpUpper.Canonical.serial ((List.range x.slots).map (fun i=>BitStream.low x.digit.w
      ((num x.digit.current/x.digit.d.val^i)%x.digit.d.val) [])) := by
  have h := final_digits x.init
  simpa [Request.init,Request.out,State.digits,tally] using h

theorem measured_rank_digits :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : Nat, ∀ x : Request,
      ∃ t ≤ C*(x.src.length+1)^e,
        FileCall.Returns D o (Fields.word x.src)
          (Fields.word (SharpUpper.Canonical.serial ((List.range x.slots).map (fun i=>
            BitStream.low x.digit.w ((num x.digit.current/x.digit.d.val^i)%x.digit.d.val) []))))
          t (C*(x.src.length+1)^e) := by
  obtain ⟨D,o,C,e,h⟩ := rank_digit_producer
  refine ⟨D,o,C,e,?_⟩
  intro x
  obtain ⟨t,ht,run_⟩ := h x
  rw [rank_output] at run_
  exact ⟨t,ht,run_⟩

#print axioms exact_prefix
#print axioms rank_digit_producer
#print axioms rank_output
#print axioms measured_rank_digits
end SharpETH.GeneralSender.Radix
