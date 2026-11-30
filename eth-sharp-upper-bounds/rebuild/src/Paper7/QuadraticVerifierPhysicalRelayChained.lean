import Paper7.QuadraticVerifierPhysicalRelayChain

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Chain
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages
open Walsh

theorem physical (F : Family 2) (M : Machine q k 2) (C : Config q k 2) (o : Fin k) (xs : List Event)
    (p u w a l : ℕ) (num : List Bool) (home:∀i,C.head i=0) (stop:M.table.get (code (read (run M C p)))=none)
    (at0:(run M C p).head o=0) (data:∀z b,(run M C p).tape o z b=Relativized.RawWriter.sourceCell (Fields.word (binary xs)) z b)
    (core:Stream.CountRun F (Loader.requested xs) (NativeBinary.memory (payload xs)) u w a l num):
    let c:=Loader.cost xs
    ∃t,t≤p+1+(c+1+u) ∧ Loader.Answer (machine F M o) (boot F o C) (output F k) 0 t (p+1+(p+(c+1+(c+w)))) a l num:=by
  obtain ⟨v,vsmall,partial_⟩:=Loader.count F xs u w a l num core
  obtain ⟨t,small,answer⟩:=run_file F M C o xs p v _ a l num home stop at0 data partial_
  exact ⟨t,small.trans (Nat.add_le_add_left vsmall _),answer⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Chain
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Chain.physical

