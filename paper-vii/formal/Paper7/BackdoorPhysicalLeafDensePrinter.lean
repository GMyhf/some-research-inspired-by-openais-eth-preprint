import Paper7.BackdoorPhysicalLeafReady

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
open Explicit CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitBlocks.Boundary.Source
open RankReduction RankReduction.Physical NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat NativePhysicalSlots.Stream

def measuredFile (L:BackdoorCount.Input n r) (B z:Support n):ReductionLanguages.Input:=
  RawFamily.binarySource (by decide:4≤252) (Explicit.Original.values n r (occurrences L).length Bᶜ.card) (contents L B z)
def volume (R D:Term k):Term k:=R.times (widthT D)
def ceiling (N R S D:Term k):Term k:=(((N.plus R).plus (S.plus D)).plus (volume R D)).plus (.constant 1)
def filled (N R S D:Term k):Family k:=.seq (prepare N R S) (Pins.matrix (loc N R S) D (dest N R S))
def terms_ (D R:Term k) (i:Fin 2):Term k:=if i=0 then D else R
def densePlan (N R S D:Term k):Plan k:=NativeGraphFrame.frame (by decide:2≤252)
  (fun i=>NativeGraphFrame.unary (by decide:2≤252) i (terms_ D R i)) (interval (dest N R S) (volume R D))

theorem dense_text (L:BackdoorCount.Input n r) (B z:Support n) (hz:z⊆B) (small:Low L B)
    (N R S D:Term k) (v:Fin k→ℕ) (nv:N.eval v=n) (rv:R.eval v=r) (sv:S.eval v=(occurrences L).length) (dv:D.eval v=Bᶜ.card):
    let A:=dest N R S;let H:=volume R D;let m:=rows 0 (memory (contents L B z)) ((filled N R S D).rows v)
    text_ ((ceiling N R S D).eval v) m (A.eval v+H.eval v) (densePlan N R S D) v=Fields.bits (LeafFile.dense (compactRows L B z)):=by
  let A:=dest N R S;let H:=volume R D;let U:=(ceiling N R S D).eval v;let qs:=compactRows L B z
  let m0:=memory (contents L B z);let m1:=rows 0 m0 ((prepare N R S).rows v);let m:=rows 0 m0 ((filled N R S D).rows v)
  have sz:qs.length=r:=List.length_ofFn
  have vol:H.eval v=r*polyCells Bᶜ.card:=by change (R.times (widthT D)).eval v=_;rw [Term.times_value,width_value,rv,dv]
  have seen:=ready L B z N R S v nv rv sv
  have data_:view m (A.eval v) (H.eval v)=Physical.raw qs:=by
    change view (rows 0 m0 ((filled N R S D).rows v)) _ _=_
    rw [filled,Family.rows,rows_append,vol];exact Pins.matrix_bytes seen D A dv le_rfl hz small
  have bound:U=n+r+((occurrences L).length+Bᶜ.card)+H.eval v+1:=by
    change (N.eval v+R.eval v)+(S.eval v+D.eval v)+H.eval v+1=_;rw [nv,rv,sv,dv]
  have body:=interval_ A H U v m (A.eval v+H.eval v) (by omega) le_rfl
  rw [data_] at body
  have fields_:(fun i=>(terms_ D R i).eval v)=parameters Bᶜ.card qs.length:=by
    funext i;fin_cases i
    · exact dv
    · exact rv.trans sz.symm
  have full:=NativeGraphFrame.framed (by decide:2≤252) (terms_ D R) (interval A H) v m (A.eval v+H.eval v) U (by
    intro i;fin_cases i
    · change D.eval v≤U;rw [dv];omega
    · change R.eval v≤U;rw [rv];omega)
  rw [fields_,body] at full;exact full

theorem dense_printer:∃P:ReductionLanguages.Decider,∃o:Fin P.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃A e:ℕ,
    PrintsWithin P o f (fun N=>A*(N+1)^e) ∧ ∀{n r:ℕ} (L:BackdoorCount.Input n r) (B z:Support n),z⊆B→Low L B→
      f (measuredFile L B z)=LeafFile.dense (compactRows L B z):=by
  let N:Term 4:=.var 0;let R:Term 4:=.var 1;let S:Term 4:=.var 2;let D:Term 4:=.var 3
  obtain ⟨P,o,f,A,e,clock,result_⟩:=physical (by decide:4≤252) (filled N R S D) (densePlan N R S D) (ceiling N R S D) ((dest N R S).plus (volume R D))
  refine ⟨P,o,f,A,e,clock,?_⟩;intro n r L B z hz small
  let v:=Explicit.Original.values n r (occurrences L).length Bᶜ.card
  have val:=result_ v (contents L B z) (Nat.zero_lt_succ _)
  have same:=val.trans (dense_text L B z hz small N R S D v rfl rfl rfl rfl)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word same).trans (Fields.word_bits _))

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original.dense_printer

