import Paper7.BackdoorPhysicalTrackChart
import Paper7.CircuitBlocksCountDevice

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafPorts
open CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized
open ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter Placement
open RankReduction.Physical

def fields (d e h:Fin B) (x:Input) (z:ℤ):Bool:=
  if h=d then RawWriter.sourceCell x z 0 else if h=e then RawWriter.sourceCell x z 1 else false
def Source (C:Config q k B) (t:Fin k) (d e:Fin B) (x:Input):Prop:=
  ∀i z h,C.tape i z h=if i=t then fields d e h x z else false

theorem placed {C:Config q k B} {t:Fin k} {d e:Fin B} {x:Input} (src:Source C t d e x) (T:Layout k K) (V:Layout B A):
    Source (fill T V Relay.Loader.blank C) (T.slot t) (V.slot d) (V.slot e) x:=by
  intro i z h;cases tx:T.lookup i with
  | none=>
    have neq:i≠T.slot t:=by intro eq;rw [eq,T.lookup_slot] at tx;contradiction
    simp only [fill,tx,Relay.Loader.blank,neq,if_false]
  | some j=>
    have ti:=T.slot_lookup i j tx;subst i
    cases vx:V.lookup h with
    | none=>
      have nd:h≠V.slot d:=by intro eq;rw [eq,V.lookup_slot] at vx;contradiction
      have ne:h≠V.slot e:=by intro eq;rw [eq,V.lookup_slot] at vx;contradiction
      simp only [fill,T.lookup_slot,vx,Relay.Loader.blank,fields,nd,ne,if_false,ite_self]
    | some b=>
      have hj:=V.slot_lookup h b vx;subst h
      simp only [fill,T.lookup_slot,V.lookup_slot,T.injective.eq_iff,V.injective.eq_iff,fields];exact src j z b

def zeroTape (a:Fin k):Fin k:=⟨0,Nat.zero_lt_of_lt a.isLt⟩
theorem initial_source (D:Decider) (a:Fin D.k) (x:Input):Source (D.initial x) (zeroTape a) 0 1 x:=by
  intro i z h;rw [source_cells]
  have test:i.val=0 ↔ i=zeroTape a:=⟨fun eq=>Fin.ext eq,fun eq=>congrArg Fin.val eq⟩
  by_cases present:i.val=0
  · rw [if_pos present,if_pos (test.mp present)];fin_cases h <;>rfl
  · rw [if_neg present,if_neg (fun eq=>present (test.mpr eq))]

abbrev bands (F:Family 2) (k:ℕ):=Relay.Loader.budget F.recordPrinter.scratch+3+k
abbrev tapes (F:Family 2) (k:ℕ):=3+bands F k
def front (F:Family 2) (D:Decider) (a:Fin D.k):Fin (tapes F D.k):=
  (EntryExtract.srcLayout (Relay.Chain.output F D.k)).slot ((Relay.Chain.send F a).slot (zeroTape a))
def rear (F:Family 2) (D:Decider):Fin (tapes F D.k):=(Placement.Shared.receiver 3 (bands F D.k)).slot 2
def begin_ (F:Family 2) (D:Decider) (a:Fin D.k) (x:Input):=
  EntryExtract.begin_ (Relay.Chain.output F D.k) (0:Fin 8) (Relay.Chain.boot F a (D.initial x))

theorem original (F:Family 2) (D:Decider) (a:Fin D.k) (x:Input):
    Source (begin_ F D a x) (front F D a) (0:Fin 10) 3 x:=by
  have first:=placed (initial_source D a x) (Relay.Chain.send F a) Relay.Chain.two
  have both:=placed (C:=Relay.Chain.boot F a (D.initial x)) first (EntryExtract.srcLayout (Relay.Chain.output F D.k)) (EntryExtract.bitLayout (0:Fin 8))
  exact both

theorem distinct (F:Family 2) (D:Decider) (a:Fin D.k):rear F D≠front F D a:=by
  let T:=EntryExtract.srcLayout (Relay.Chain.output F D.k)
  have dead:T.lookup (rear F D)=none:=by
    change (Placement.Shared.sender _ _).lookup ((Placement.Shared.receiver 3 (bands F D.k)).slot 2)=_
    rw [Placement.Shared.overlap];rfl
  intro eq
  have used:=T.lookup_slot ((Relay.Chain.send F a).slot (zeroTape a))
  change T.lookup (front F D a)=_ at used;rw [←eq,dead] at used;contradiction

end Paper7.QuadraticVerifier.BackdoorCount.LeafPorts
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafPorts.original
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafPorts.distinct

