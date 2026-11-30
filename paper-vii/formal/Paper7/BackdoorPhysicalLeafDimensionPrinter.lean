import Paper7.BackdoorPhysicalLeafDimension
import Paper7.BackdoorPhysicalLeafDensePrinter

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
open Explicit CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitBlocks.Boundary.Source
open RankReduction RankReduction.Physical NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat Public NativePhysicalSlots.Stream

def source (L:BackdoorCount.Input n r) (B z:Support n):ReductionLanguages.Input:=
  RawFamily.binarySource (by decide:3≤252) ![n,r,(occurrences L).length] (contents L B z)
def max_ (N R S:Term k):Term k:=((N.plus R).plus (S.plus (rawSize N R S))).plus (.constant 1)
def dimensions (N R S:Term k):Fin 4→Term (k+1):=![N.up,R.up,S.up,index]
def measuredPlan (N R S:Term k):Plan k:=
  let nums:=dimensions N R S
  select_ (rankTag N R S) (NativeGraphFrame.frame (by decide:4≤252) (fun i=>NativeGraphFrame.unary (by decide:4≤252) i (nums i))
    (interval (.constant 0) (rawSize N R S).up))

theorem measured_text (L:BackdoorCount.Input n r) (B z:Support n) (N R S:Term k) (v:Fin k→ℕ)
    (nv:N.eval v=n) (rv:R.eval v=r) (sv:S.eval v=(occurrences L).length):
    let m:=rows 0 (memory (contents L B z)) ((prepare N R S).rows v)
    text_ ((max_ N R S).eval v) m ((dest N R S).eval v) (measuredPlan N R S) v=Fields.bits (measuredFile L B z):=by
  let raw:=contents L B z;let s:=(occurrences L).length;let d:=Bᶜ.card
  let old:=memory raw;let m:=rows 0 old ((prepare N R S).rows v);let C:=(dest N R S).eval v;let U:=(max_ N R S).eval v
  let sz:=rawSize N R S
  have len:sz.eval v=raw.length:=by change (N.eval v+N.eval v+(S.times R).eval v)+(S.times N).eval v=_;rw [Term.times_value,Term.times_value,nv,rv,sv,word_length]
  have ceiling_:U=n+r+(s+sz.eval v)+1:=by change N.eval v+R.eval v+(S.eval v+sz.eval v)+1=_;rw [nv,rv,sv]
  have room:sz.eval v≤C:=by change _≤(endRank (loc N R S).book N).eval v;rw [rank_end];change _≤sz.eval v+N.eval v+_;omega
  have dsmall:d≤n:=by simpa only [d,Fintype.card_fin] using Finset.card_le_univ Bᶜ
  have kept:=prepare_kept N R S v old
  have read_:view m 0 (sz.eval v)=raw:=by
    rw [GateQueries.view_stable 0 (sz.eval v) (sz.eval v) old m kept (by omega),len];exact memory_view raw
  let vals:=dimensions N R S;let y:=extend v d
  let payload:=interval (.constant 0) sz.up
  have bd:sz.up.eval y=sz.eval v:=Term.lifted ..
  have pay:text_ U m C payload y=raw:=by
    have h:=interval_ (.constant 0) sz.up U y m C (by rw [bd];omega) (by change 0+sz.up.eval y≤C;rw [bd];omega)
    change text_ U m C payload y=view m 0 (sz.up.eval y) at h;rw [bd,read_] at h;exact h
  have env:(fun i=> (vals i).eval y)=Explicit.Original.values n r s d:=by
    funext i;fin_cases i
    · exact (Term.lifted ..).trans nv
    · exact (Term.lifted ..).trans rv
    · exact (Term.lifted ..).trans sv
    · exact index_value ..
  have bounded:∀i,(vals i).eval y≤U:=by
    intro i;have eq:=congrFun env i;rw [eq];fin_cases i <;>change _≤U
    · change n≤U;omega
    · change r≤U;omega
    · change s≤U;omega
    · change d≤U;omega
  let body:=NativeGraphFrame.frame (by decide:4≤252) (fun i=>NativeGraphFrame.unary (by decide:4≤252) i (vals i)) payload
  have only_:=selected_ (rankTag N R S) body U m C d v (by omega) (fun j _=>rank_tag L B z N R S v nv rv sv j)
  have packed:=NativeGraphFrame.framed (by decide:4≤252) vals payload y m C U bounded
  rw [env,pay] at packed;exact only_.trans packed

theorem measure_printer:∃P:ReductionLanguages.Decider,∃o:Fin P.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃A e:ℕ,
    PrintsWithin P o f (fun N=>A*(N+1)^e) ∧ ∀{n r:ℕ} (L:BackdoorCount.Input n r) (B z:Support n),f (source L B z)=measuredFile L B z:=by
  let N:Term 3:=.var 0;let R:Term 3:=.var 1;let S:Term 3:=.var 2
  obtain ⟨P,o,f,A,e,clock,result_⟩:=physical (by decide:3≤252) (prepare N R S) (measuredPlan N R S) (max_ N R S) (dest N R S)
  refine ⟨P,o,f,A,e,clock,?_⟩;intro n r L B z
  let v:Fin 3→ℕ:=![n,r,(occurrences L).length]
  have val:=result_ v (contents L B z) (Nat.zero_lt_succ _)
  have same:=val.trans (measured_text L B z N R S v rfl rfl rfl)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word same).trans (Fields.word_bits _))

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original.measure_printer

