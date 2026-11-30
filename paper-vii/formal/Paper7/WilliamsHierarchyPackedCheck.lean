import Paper7.WilliamsHierarchyDiagonalCheck
import Paper7.MainUniformWorkTape
import Paper7.NativeDfsFileSplit

/-! The verifier recovers the split point after nondeterministic
overwriting using the actual total length. No position or prepared
machine description is passed as advice. -/
noncomputable section
namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape MainUniform MainUniform.Numbers NativeDfsControl NativeDfsControl.Files
open NativeValueOracle.Capped CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def block (x:Word):ℕ:=2^(x.length+1)
def medium (x v:Word):Word:=v++false::x
theorem measured (x v:Word) (length_:v.length=block x):
    Nat.clog 2 (medium x v).length=x.length+2:=by
  have len:(medium x v).length=2^(x.length+1)+x.length+1:=by unfold medium;rw [List.length_append,List.length_cons,length_,block];omega
  have one:x.length+1≤2^(x.length+1):=(Nat.lt_two_pow_self).le
  have greater:2^(x.length+1)<(medium x v).length:=by rw [len];omega
  have upper:(medium x v).length≤2^(x.length+2):=by rw [len,show x.length+2=x.length+1+1 by omega,pow_succ];omega
  have h:Nat.clog 2 (medium x v).length≤x.length+2:=(Nat.clog_le_iff_le_pow (by decide)).mpr upper
  by_contra! ne
  have below:Nat.clog 2 (medium x v).length≤x.length+1:=by omega
  exact greater.not_ge ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right Nat.zero_lt_two below))
namespace Check
def disk (u:Check):Word:=medium u.x u.choices
theorem decode:Prints disk file:=by
  have len:N disk (fun u=>(disk u).length):=(copy disk).length_.computes
  have lg:=Schedule.log_ disk (fun u=>(disk u).length) (by intro u;unfold disk medium;simp) len
  have n:N disk (fun u=>u.x.length):=by
    apply (minus lg (const disk 2)).congr;intro u;dsimp only;rw [show Nat.clog 2 u.disk.length=u.x.length+2 from measured u.x u.choices u.filled,Nat.add_sub_cancel]
  have v:N disk (fun u=>u.choices.length):=by
    apply (minus len (plus n (const disk 1))).congr;intro u;simp only [disk,medium,List.length_append,List.length_cons,Nat.add_sub_cancel]
  have first:=((totalize v).both (copy disk)).then_ (splitAt_ Check.choices (fun u:Check=>false::u.x) (fun u=>tally u.choices.length) (fun _=>List.length_replicate))
  exact (first.second.then_ (dropOne (fun _:Check=>false) x)).both first.first
theorem printed:Prints disk (fun u=>[u.answer]):=decode.then_ compiled
end Check
def lead (x:Word):Word:=medium x (tally (block x))
def allowance (x:Word):ℕ:=x.length+block x
theorem prepare:WorkTape.Priced allowance (id:Word→Word) lead:=by
  have n:N (id:Word→Word) (fun s=>s.length+1):=plus (copy id).length_.computes (const id 1)
  have bag:=WorkTape.exponential (id:Word→Word) (fun x=>x.length+1) n
  have both:=WorkTape.preserve bag (fun _=>Nat.le_add_right ..)
  let mid:=fun x:Word=>pair (tally (block x)) x
  have form:Computes mid lead:=(copy mid).computes.first.append ((constant mid [false]).computes.append (copy mid).computes.second)
  exact WorkTape.read_after both (fun _=>Nat.le_add_right ..) form
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.Check.printed
#print axioms Paper7.WilliamsHierarchy.prepare
