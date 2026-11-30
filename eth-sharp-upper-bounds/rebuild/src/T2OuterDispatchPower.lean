import TrackPower
import CanonicalLoop

namespace SharpETH.GeneralSender.ClauseBank

open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open SharpETH.Compact (Coeff)
open SharpETH.Compact.ActualTrack (operation prints_one)
open SharpUpper.Canonical.Loop (computes_trajectory)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure GreedyPower where
  exp : Nat
  width : Nat
  base : Coeff width

def GreedyPower.raw (s : GreedyPower) :=
  pair (tally s.exp) (pair (tally s.width) (encode s.width s.base))

def GreedyPower.state (s : GreedyPower) (j : Nat) :=
  pair (tally (s.exp-j)) (pair (tally s.width)
    (pair (encode s.width s.base) (encode s.width (s.base^min j s.exp))))

structure GreedyPowerTick where
  rem : Nat
  width : Nat
  base : Coeff width
  acc : Coeff width

def GreedyPowerTick.raw (s : GreedyPowerTick) :=
  false :: pair (tally s.rem) (pair (tally s.width)
    (pair (encode s.width s.base) (encode s.width s.acc)))

def GreedyPowerTick.result (s : GreedyPowerTick) :=
  decide (s.rem=0) :: pair (tally (s.rem-1)) (pair (tally s.width)
    (pair (encode s.width s.base)
      (encode s.width (if s.rem=0 then s.acc else s.base*s.acc))))

theorem actual_greedy_power_tick : Prints GreedyPowerTick.raw GreedyPowerTick.result := by
  let r := dropOne (fun _ : GreedyPowerTick=>false)
    (fun s=>pair (tally s.rem) (pair (tally s.width)
      (pair (encode s.width s.base) (encode s.width s.acc))))
  let remain := r.first
  let p := r.second.first
  let b := r.second.second.first
  let a := r.second.second.second
  let mul := operation true p b a
  have result : Prints GreedyPowerTick.raw
      (fun s=>encode s.width (if s.rem=0 then s.acc else s.base*s.acc)) := by
    apply (remain.ifEmpty a mul).congr
    intro s
    by_cases h : s.rem=0 <;> simp [h,tally]
  have rem : Prints GreedyPowerTick.raw (fun s=>tally (s.rem-1)) := by
    have up : Prints GreedyPowerTick.raw (fun s=>tally (s.rem-1+1)) := by
      apply (remain.ifEmpty (constant _ [true]) remain).congr
      intro s
      cases s.rem <;> simp [tally]
    exact up.then_ (predecessor (fun s : GreedyPowerTick=>s.rem-1))
  have mark : Prints GreedyPowerTick.raw (fun s=>[decide (s.rem=0)]) := by
    apply (remain.ifEmpty (constant _ [true]) (constant _ [false])).congr
    intro s
    cases s.rem <;> simp [tally]
  exact mark.append (rem.both (p.both (b.both result)))

theorem greedyPower_state_length (s : GreedyPower) (j : Nat) :
    (s.state j).length = 2*(s.exp-j)+5*s.width+3 := by
  unfold GreedyPower.state
  have plen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
    by
      change (Fields.unary a.length ++ (a ++ b)).length = _
      rw [List.length_append,List.length_append,ResidueSegments.unary_length]
      omega
  rw [plen,plen,plen]
  simp only [encode_length,tally,List.length_replicate]
  omega

/-- Uniform polynomial-size arithmetic on the limit. The cap is stored
and manipulated only as fixed-width residues throughout this run. -/
theorem actual_greedy_power :
    Computes GreedyPower.raw (fun s=>encode s.width (s.base^s.exp)) := by
  let N (s : GreedyPower) := s.exp+1
  let tr := GreedyPower.state
  let r := copy GreedyPower.raw
  have begin : Prints GreedyPower.raw (fun s=>tr s 0) := by
    simpa [tr,GreedyPower.state] using
      r.first.both (r.second.first.both (r.second.second.both (prints_one r.second.first)))
  let tick (p : Σ s : GreedyPower,Fin (N s)) : GreedyPowerTick :=
    ⟨p.1.exp-p.2.val,p.1.width,p.1.base,p.1.base^min p.2.val p.1.exp⟩
  have cb : Computes (fun p : Σ s : GreedyPower, Fin (N s)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply ((actual_greedy_power_tick.reindex tick).computes).congr
    intro p
    have H:=p.2.isLt
    change p.2.val<p.1.exp+1 at H
    have diff : p.1.exp-p.2.val-1=p.1.exp-(p.2.val+1) := by omega
    change (decide (p.1.exp-p.2.val=0)::pair (tally (p.1.exp-p.2.val-1))
      (pair (tally p.1.width) (pair (encode p.1.width p.1.base)
        (encode p.1.width (if p.1.exp-p.2.val=0 then p.1.base^min p.2.val p.1.exp
          else p.1.base*(p.1.base^min p.2.val p.1.exp)))))) = _
    rw [diff]
    by_cases e : p.2.val<p.1.exp
    · have a : p.1.exp-p.2.val≠0 := by omega
      have b : p.2.val+1≤p.1.exp := by omega
      have d : ¬ p.2.val=p.1.exp := ne_of_lt e
      simp [N,tr,GreedyPower.state,a,d,min_eq_left e.le,min_eq_left b,pow_succ']
    · have a : p.2.val=p.1.exp := by omega
      simp [N,tr,GreedyPower.state,a]
  have stay (s : GreedyPower) (j : Nat) : (tr s j).length ≤ (tr s 0).length := by
    simp only [tr,greedyPower_state_length,Nat.sub_zero]
    have h := Nat.sub_le s.exp j
    omega
  have run_ := @computes_trajectory GreedyPower N tr (fun _=>Nat.succ_pos _) 1 1
    (by intro s; simp only [N,tr,greedyPower_state_length,Nat.sub_zero,pow_one,one_mul];omega)
    (by intro s i _; simp only [pow_one,one_mul]; exact (stay s i).trans (Nat.le_succ _)) cb
  have out : Prints (fun s : GreedyPower=>tr s (N s)) (fun s=>encode s.width (s.base^s.exp)) := by
    apply ((copy (fun s : GreedyPower=>tr s (N s))).second.second.second).congr
    intro s
    simp [N]
  exact begin.computes.then_ (run_.then_ out.computes)

#print axioms actual_greedy_power_tick
#print axioms greedyPower_state_length
#print axioms actual_greedy_power
end SharpETH.GeneralSender.ClauseBank




