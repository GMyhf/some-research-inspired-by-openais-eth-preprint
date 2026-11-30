import Paper7.BackdoorPhysicalSource

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original
open Scan Search CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter RankReduction.Physical.Walsh.Replay

def record (s:State n):List Bool:=s.1::allowed s.2
theorem read_register {l:Layout k} {v:Fin k→ℕ} {m:ℤ→Bool} {s:State n} (h:Register l v m s):
    view m (l.live.eval v) (n+1)=record s:=by
  rw [view_ofFn];apply List.ext_getElem
  · simp only [List.length_ofFn,record,List.length_cons,allowed]
  · intro j hi hj;cases j with
    | zero=>simpa only [List.getElem_ofFn,Nat.add_zero,record,List.getElem_cons_zero] using h.live
    | succ j=>
      have bound:j<n:=by simpa only [List.length_ofFn,Nat.succ_lt_succ_iff] using hi
      have cmp:l.live.eval v+(j+1)=l.live.eval v+1+j:=by omega
      simpa only [List.getElem_ofFn,cmp,record,List.getElem_cons_succ,allowed,memAt,dif_pos bound] using h.mask j bound

def job:=runRound srcLayout srcOverflow
def input (L:Input n r) (A:Support n) (b:ℕ):ReductionLanguages.Input:=
  RawFamily.binarySource (by decide:4≤252) (values n r (occurrences L).length (min b n)) (payload L A)

theorem machine:
    ∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀{n r:ℕ} (L:Input n r) (A:Support n) (b:ℕ),
      let x:=input L A b;let space:=K*(x.1+1)^e
      ∃t,∃s:State n,t≤3^(min b n)*space ∧ NativeDfsReplayExport.Saved job srcLayout.live width D o x t space (record s) ∧
        (s.1=true ↔ ∃B:Support n,B⊆A ∧ B.card≤b ∧ Low L B) ∧ (s.1=true → s.2⊆A ∧ s.2.card≤b ∧ Low L s.2):=by
  obtain ⟨D,o,C,e,print_⟩:=NativeDfsReplayExport.standard (by decide:4≤252) [false] job lengthT srcLayout.live width
  refine ⟨D,o,2*C,e,?_⟩;intro n r L A b
  let h:=min b n;let s:=(occurrences L).length;let v:=values n r s h;let xs:=payload L A;let x:=input L A b
  let m:=memory (false::xs);let cap:=C*(x.1+1)^e
  have len:xs.length=lengthT.eval v:=(payload_length L A).trans (length_value n r s h).symm
  have frame:=file_bank L A h
  obtain ⟨p,small,more,done_,reg,status,correct⟩:=executed srcLayout srcOverflow v m L A h frame.1 frame.2.1
  obtain ⟨t,time_,out⟩:=print_ v xs p len frame.2.2 more done_
  let st:=result L A (Trits.word h p)
  have word_:view (pass srcLayout srcOverflow v m (p+1)) (srcLayout.live.eval v) (width.eval v)=record st:=read_register reg
  change NativeDfsReplayExport.Saved job srcLayout.live width D o x t cap (view (pass srcLayout srcOverflow v m (p+1)) _ _) at out
  rw [word_] at out
  have less:p+2≤2*3^h:=by have pos:0<3^h:=pow_pos (by decide) _;omega
  have lt:t≤(p+2)*cap:=time_
  have budget:(2*C)*(x.1+1)^e=2*cap:=by dsimp only [cap];ring
  refine ⟨t,st,?_,?_,?_,?_⟩
  · change t≤3^h*((2*C)*(x.1+1)^e);rw [budget];exact (lt.trans (Nat.mul_le_mul_right _ less)).trans_eq (by ring)
  · obtain ⟨all_,stop,home,bits⟩:=out;refine ⟨?_,stop,home,bits⟩;intro u hu q
    have used:=all_ u hu q;have scale:((cap:ℕ):ℤ)≤(((2*C)*(x.1+1)^e:ℕ):ℤ):=by exact_mod_cast (show cap≤(2*C)*(x.1+1)^e by rw [budget];omega)
    exact ⟨(neg_le_neg scale).trans used.1,used.2.trans scale⟩
  · apply status.trans;constructor
    · rintro ⟨B,permit,small_,low⟩;exact ⟨B,permit,small_.trans (min_le_left ..),low⟩
    · rintro ⟨B,permit,small_,low⟩;exact ⟨B,permit,le_min small_ (by simpa using Finset.card_le_univ B),low⟩
  · intro ok;obtain ⟨inside,sz,low⟩:=correct ok;exact ⟨inside,sz.trans (min_le_left ..),low⟩

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original.machine
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original.read_register
