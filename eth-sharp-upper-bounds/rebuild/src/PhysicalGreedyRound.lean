import PhysicalGreedyRanked

namespace ETHSharpOuter.PhysicalGreedy.Rounds
open Paper7 Paper7.NativeDfsControl ETHSharpOuter.PhysicalGreedy
open Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

/-- Prefix records are stored newest first. A valid emitted rank is one
accepted row address; no decoded candidate menu is stored. -/
structure Frame where
  fuel : Word
  zero : Word
  sentinel : Word
  limit : Word
  cnf : Word
  basis : Word
  accepted : Word

def Frame.body (s : Frame) : Word := pair s.cnf (pair s.basis s.accepted)

def Frame.stable (s : Frame) : Word := pair s.zero (pair s.sentinel (pair s.limit (pair s.cnf s.basis)))

def Frame.encode (s : Frame) : Word := pair s.fuel (pair s.stable s.accepted)

def Frame.seed (s : Frame) : Bank := ⟨s.zero,s.zero,s.sentinel,pair s.limit s.body⟩

structure Round where
  s : Frame
  tail : Word
  fuel_eq : s.fuel = true::tail
  out : Bank

def Round.next (r : Round) : Frame :=
  { r.s with fuel := r.tail, accepted := pair r.out.incumbentRank r.s.accepted }

def Round.flag (r : Round) : Bool := decide (r.tail.length=0)
def Round.input (r : Round) : Word := false::r.s.encode
def Round.reply (r : Round) : Word := pair r.out.encode r.input

theorem preparation : Prints Round.input (fun r => r.s.seed.encode) := by
  have a : Prints Round.input (fun r : Round => r.s.encode) := dropOne (fun _=>false) _
  have a' : Prints Round.input (fun r : Round => pair r.s.fuel (pair r.s.stable r.s.accepted)) := a
  have st : Prints Round.input (fun r : Round => pair r.s.zero (pair r.s.sentinel (pair r.s.limit (pair r.s.cnf r.s.basis)))) := a'.second.first
  have z := st.first
  have count := st.second.first
  have limit := st.second.second.first
  have cnf := st.second.second.second.first
  have basis := st.second.second.second.second
  exact z.both (z.both (count.both (limit.both (cnf.both (basis.both a'.second.second)))))

theorem commit : Prints Round.reply (fun r => r.flag::r.next.encode) := by
  have ret : Prints Round.reply (fun r : Round => r.out.encode) := fst_ _ _
  have ret' : Prints Round.reply (fun r : Round =>
    pair r.out.candidate (pair r.out.incumbentRank (pair r.out.incumbentCount r.out.context))) := ret
  have win := ret'.second.first
  have orig : Prints Round.reply Round.input := snd_ _ _
  have a : Prints Round.reply (fun r : Round => r.s.encode) := orig.then_ (dropOne (fun _=>false) _)
  have a' : Prints Round.reply (fun r : Round => pair r.s.fuel (pair r.s.stable r.s.accepted)) := a
  have rest : Prints Round.reply (fun r : Round=>r.tail) :=
    (a'.first.congr (fun r=>r.fuel_eq)).then_ (dropOne (fun _=>true) _)
  have done_ : Prints Round.reply (fun r : Round=>[r.flag]) := by
    apply (rest.ifEmpty (constant _ [true]) (constant _ [false])).congr
    intro r
    by_cases h:r.tail.length=0 <;> simp [Round.flag,h]
  exact done_.append (rest.both (a'.second.first.both (win.both a'.second.second)))

/-- Actual scored selector is called once, then its actual winning field is
appended to the accepted stack on the same composed finite-control run. -/
theorem one (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∀ r : Round, ∀ t W,
      FileCall.Returns D d (Fields.word r.s.seed.encode) (Fields.word r.out.encode) t W →
      let P := C*(r.input.length+r.out.encode.length+1)^e
      ∃ u ≤ P+t, FileCall.Returns Z o (Fields.word r.input) (Fields.word (r.flag::r.next.encode)) u (P+W) :=
  callback preparation commit D d

private theorem pair_len (x y : Word) : (pair x y).length = 2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

theorem commit_length (r : Round) :
    r.next.encode.length = r.s.encode.length+ 2*r.out.incumbentRank.length-1 := by
  have hf := congrArg List.length r.fuel_eq
  change r.s.fuel.length=r.tail.length+1 at hf
  change (pair r.tail (pair r.s.stable (pair r.out.incumbentRank r.s.accepted))).length = _
  simp only [Frame.encode,pair_len]
  omega

theorem immutable (r : Round) :
    r.next.cnf = r.s.cnf ∧ r.next.basis = r.s.basis ∧ r.next.stable = r.s.stable := ⟨rfl,rfl,rfl⟩

#print axioms one
#print axioms commit_length
#print axioms immutable
end ETHSharpOuter.PhysicalGreedy.Rounds


