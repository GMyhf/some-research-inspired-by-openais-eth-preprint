import PhysicalGreedyScoredRounds

namespace ETHSharpOuter.PhysicalGreedy.Rounds
open Paper7 Paper7.NativeDfsControl ETHSharpOuter.PhysicalGreedy
open Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

/-- Keep only the latest actual compact score in a separate word. It is
not fed into the accepted-prefix body or into the next score request. -/
def keepScore (score : Word) (s : Frame) : Word := pair score s.encode

structure CountRound where
  r : Round
  previous : Word

def CountRound.input (q : CountRound) := false::keepScore q.previous q.r.s
def CountRound.reply (q : CountRound) := pair q.r.out.encode q.input

theorem counted_prep : Prints CountRound.input (fun q => q.r.s.seed.encode) := by
  have raw : Prints CountRound.input (fun q : CountRound => pair q.previous q.r.s.encode) :=
    dropOne (fun _=>false) (fun q : CountRound=>keepScore q.previous q.r.s)
  exact (raw.second.tag false).then_ (preparation.reindex CountRound.r)

theorem counted_commit : Prints CountRound.reply
    (fun q => q.r.flag::keepScore q.r.out.incumbentCount q.r.next) := by
  have out : Prints CountRound.reply (fun q : CountRound =>
    pair q.r.out.candidate (pair q.r.out.incumbentRank (pair q.r.out.incumbentCount q.r.out.context))) := fst_ _ _
  have old : Prints CountRound.reply (fun q : CountRound => false::keepScore q.previous q.r.s) := snd_ _ _
  have raw : Prints CountRound.reply (fun q : CountRound => pair q.previous q.r.s.encode) :=
    old.then_ (dropOne (fun _=>false) (fun q : CountRound=>keepScore q.previous q.r.s))
  have orig := raw.second.tag false
  have act := (out.both orig).then_ (commit.reindex CountRound.r)
  have flag := act.then_ (Paper7.NativeDfsLeaf.MaskFile.takeBit (fun q : CountRound=>q.r.flag) (fun q=>q.r.next.encode))
  have next := act.then_ (dropOne (fun q : CountRound=>q.r.flag) (fun q=>q.r.next.encode))
  exact flag.append (out.second.second.first.both next)

theorem counted_one (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∀ q : CountRound, ∀ t W,
      FileCall.Returns D d (Fields.word q.r.s.seed.encode) (Fields.word q.r.out.encode) t W →
      let P := C*(q.input.length+q.r.out.encode.length+1)^e
      ∃ u ≤ P+t, FileCall.Returns Z o (Fields.word q.input)
        (Fields.word (q.r.flag::keepScore q.r.out.incumbentCount q.r.next)) u (P+W) :=
  callback counted_prep counted_commit D d

#print axioms counted_one
end ETHSharpOuter.PhysicalGreedy.Rounds

