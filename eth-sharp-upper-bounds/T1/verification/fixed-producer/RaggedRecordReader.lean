import CanonicalRagged
import CanonicalLoop
import Paper7.NativeDfsComparedFields
import Paper7.NativeDfsParameterTuple

/-! CP74's ordinary machine reads one exact ragged record, not an oracle read. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7.NativeDfsControl.Files
open Paper7.ReductionLanguages hiding pair
open SharpUpper.Canonical.Loop
abbrev serial := SharpUpper.Canonical.serial

theorem serial_cons (x : Word) (xs : List Word) :
    serial (x::xs) = pair x (serial xs) := by
  simp [serial, SharpUpper.Canonical.serial, SharpUpper.Canonical.pair,
    SharpUpper.Canonical.unary, SharpUpper.Canonical.tally, pair,
    Paper7.CircuitLanguages.Relativized.Counter.Tagged.pairWord,
    Paper7.CircuitLanguages.Fields.unary, List.append_assoc]

theorem serial_drop_le (xs : List Word) (j : Nat) :
    (serial (xs.drop j)).length ≤ (serial xs).length := by
  unfold serial SharpUpper.Canonical.serial
  exact ((List.drop_sublist j xs).flatMap _).length_le

private theorem pair_size (x y : Word) : (pair x y).length = 2*x.length+y.length+1 := by
  simp [pair, Paper7.CircuitLanguages.Relativized.Counter.Tagged.pairWord,
    Paper7.CircuitLanguages.Fields.unary]
  omega

def readerState (xs : List Word) (j i : Nat) : Word :=
  pair (tally (j+1-i)) (serial (xs.drop (min i j)))

theorem read_serial :
    Computes (fun x : Σ xs : List Word, Fin xs.length => pair (serial x.1) (tally x.2.val))
      (fun x => x.1.get x.2) := by
  let I := Σ xs : List Word, Fin xs.length
  let steps : I → Nat := fun x => x.2.val+1
  let state : I → Nat → Word := fun x i => readerState x.1 x.2.val i
  have tick :
      Computes (fun z : Σ x : I, Fin (steps x) => false::state z.1 z.2.val)
        (fun z => decide (z.2.val+1=steps z.1)::state z.1 (z.2.val+1)) := by
    let J := Σ x : I, Fin (steps x)
    let input : J → Word := fun z => false::state z.1 z.2.val
    let r : J → Nat := fun z => steps z.1-z.2.val
    let rem : J → List Word := fun z => z.1.1.drop (min z.2.val z.1.2.val)
    have pos (z : J) : 0 < r z := Nat.sub_pos_of_lt z.2.isLt
    have pair_ : Prints input (fun z => pair (tally (r z)) (serial (rem z))) :=
      dropOne (fun _ => false) _
    have before (z : J) : (rem z).headD [] :: (rem z).tail = rem z := by
      have lt := z.1.2.isLt
      have h : 0 < (rem z).length := by
        simp only [rem,List.length_drop]
        exact Nat.sub_pos_of_lt ((Nat.min_le_right ..).trans_lt lt)
      generalize hx : rem z = xs at *
      cases xs <;> simp_all
    have tail : Prints input (fun z => serial (rem z).tail) := by
      apply Prints.second (a:=fun z=> (rem z).headD [])
      exact pair_.second.congr (fun z => by rw [←serial_cons,before])
    have count : Prints input (fun z => tally (r z-1)) := by
      have p := dropOne (fun _ : J => true) (fun z => tally (r z-1))
      apply pair_.first.then_
      obtain ⟨D,o,f,A,e,clk,h⟩ := p
      refine ⟨D,o,f,A,e,clk,?_⟩
      intro z
      have hr : tally (r z) = true :: tally (r z-1) := by
        obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (pos z))
        simp [hy,tally,List.replicate_succ]
      change f (Paper7.CircuitLanguages.Fields.word (tally (r z))) = _
      rw [hr]
      exact h z
    have select : Prints input (fun z => serial (z.1.1.drop (min (z.2.val+1) z.1.2.val))) := by
      apply (count.ifEmpty pair_.second tail).congr
      intro z
      have lt : z.2.val < z.1.2.val+1 := z.2.isLt
      by_cases last : z.2.val=z.1.2.val
      · have hz : r z - 1 = 0 := by dsimp [r,steps]; omega
        simp [last,hz,tally,rem]
      · have hp : r z-1 ≠ 0 := by dsimp [r,steps]; omega
        have h1 : min z.2.val z.1.2.val = z.2.val := Nat.min_eq_left (by omega)
        have h2 : min (z.2.val+1) z.1.2.val = z.2.val+1 := Nat.min_eq_left (by omega)
        simp [hp,tally,rem,h1,h2,List.tail_drop]
    have flag : Prints input (fun z => [decide (z.2.val+1=steps z.1)]) := by
      apply (count.ifEmpty (constant input [true]) (constant input [false])).congr
      intro z
      have h : r z-1=0 ↔ z.2.val+1=steps z.1 := by
        have le := z.2.isLt
        dsimp [r]
        omega
      by_cases b : z.2.val+1=steps z.1 <;> simp [tally,h,b]
    have out := flag.append (count.both select)
    apply out.computes.congr
    intro z
    have he : r z-1 = steps z.1-(z.2.val+1) := by dsimp [r]; omega
    simp [state,readerState,he,steps]
  have cap (x : I) (j : Nat) (h : j ≤ steps x) :
      (state x j).length ≤ (state x 0).length+1 := by
    have d := serial_drop_le x.1 (min j x.2.val)
    simp only [state,readerState,pair_size,tally,List.length_replicate,
      Nat.min_eq_left (Nat.zero_le _),List.drop_zero]
    omega
  have tcap (x : I) : steps x ≤ (state x 0).length+1 := by
    simp only [steps,state,readerState,pair_size,tally,List.length_replicate,
      Nat.sub_zero]
    omega
  have loop := computes_trajectory steps state (fun x=>Nat.zero_lt_succ _)
      (B:=1) (e:=1) (by simpa only [Nat.one_mul,pow_one] using tcap)
      (by simpa only [Nat.one_mul,pow_one] using cap) tick
  let src : I → Word := fun x=>pair (serial x.1) (tally x.2.val)
  have init : Prints src (fun x=>state x 0) := by
    let a := copy src
    have c := a.second.append (constant src [true])
    apply (c.both a.first).congr
    intro x
    simp [state,readerState,tally,List.replicate_add]
  have stop : Prints (fun x=>state x (steps x)) (fun x=>x.1.get x.2) := by
    have hx (x : I) :
        state x (steps x) = pair [] (pair (x.1.get x.2) (serial (x.1.drop (x.2.val+1)))) := by
      simp only [state,steps,readerState,Nat.sub_self,tally,List.replicate_zero,
        Nat.min_eq_right (Nat.le_succ _)]
      congr 1
      rw [←serial_cons]
      congr 1
      exact (List.getElem_cons_drop (l:=x.1) x.2.isLt).symm
    exact ((copy (fun x=>state x (steps x))).congr hx).second.first
  exact init.computes.then_ (loop.then_ stop.computes)

#print axioms serial_cons
#print axioms read_serial
end
end SharpETH.Fixed.Producer
