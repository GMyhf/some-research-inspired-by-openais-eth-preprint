import Paper7.CircuitLanguageDecoderStrong
import Paper7.CircuitOracleThinHeader

/-! A genuine partial decoder returns a physical validity bit, followed
by the decoded word on success. A fixed transducer substitutes an
arbitrary fixed fallback on failure and copies every success bit. -/
namespace Paper7.CircuitLanguages.Preparation.Decoder.Optional
open Relativized Counter WordSimulation.MultiTape ReductionLanguages

def coded : Option Input→Input
  | none=>Fields.word [false]
  | some z=>Fields.word (true::Fields.bits z)
structure Reader where
  device : Decider
  port : Fin device.k
  value : Input→Option Input
  coeff : ℕ
  degree : ℕ
  reads : PrintsWithin device port (fun x=>coded (value x)) (fun n=>coeff*(n+1)^degree)

def guard (s : Snap 1) := s.value
def advance : Piece 1:=.ofCode (Control.single (fun _=>⟨.right,fun _=>.stay,none⟩))
def copyTail : Piece 1:=advance.thenDo (.ofCode (scan some (fun _=>false)))
def sanitize (fallback : Input) := Control.choose guard copyTail (.write (Fields.bits fallback))
def fee (fallback : Input) (n : ℕ) := 2*n+2*fallback.1+12

theorem first (b : Bool) (w : Word) : Control.guardAt guard (Fields.word (b::w)) Data.empty=b := by
  change RawWriter.sourceCell (Fields.word (b::w)) 0 0=b
  exact (Tagged.at_first [] w b).1

theorem strip (w : Word) (A : Word→Bool) :
    ∃d : Data 1,Runs copyTail (Fields.word (true::w)) A Data.empty d (2+w.length) ∧ d.word=w := by
  let x:=Fields.word (true::w)
  let d : Data 1:=⟨1,fun _=>0,[]⟩
  have atTag : Runs advance x A Data.empty d 1 := by
    exact ⟨(1:Fin 2),1,le_rfl,rfl,rfl⟩
  have cp:=ThinQuery.copied [true] w A (fun _ : Fin 1=>0) []
  rw [List.nil_append] at cp
  exact ⟨_,run_join atTag cp,rfl⟩

theorem cleaned (fallback : Input) (o : Option Input) :
    At (warm (sanitize fallback)) (port 1) (coded o) (o.getD fallback) (fee fallback (coded o).1) := by
  cases o with
  | none=>
    have path:=Control.chosen_no guard copyTail (.write (Fields.bits fallback)) (coded none) (fun _=>false) Data.empty _
      (first false []) (run_write (Fields.bits fallback) (coded none) (fun _=>false) Data.empty)
    obtain ⟨t,lt,ok,head,word⟩:=warmed path
    simp only [Data.empty,List.nil_append,Fields.word_bits] at word
    have small : t≤fee fallback (coded none).1:=by
      simp only [Data.empty,List.nil_append,Fields.bits,List.length_ofFn] at lt
      unfold fee;omega
    exact ⟨t,small,ok,head,word⟩
  | some z=>
    obtain ⟨d,cp,bytes⟩:=strip (Fields.bits z) (fun _=>false)
    have path:=Control.chosen_yes guard copyTail (.write (Fields.bits fallback)) (coded (some z)) (fun _=>false) Data.empty d (first true _) cp
    obtain ⟨t,lt,ok,head,word⟩:=warmed path
    rw [bytes,Fields.word_bits] at word
    rw [bytes] at lt
    simp only [Fields.bits,List.length_ofFn] at lt
    have small : t≤fee fallback (coded (some z)).1:=by
      change t≤2*((true::Fields.bits z).length)+2*fallback.1+12
      simp only [List.length_cons,Fields.bits,List.length_ofFn];omega
    exact ⟨t,small,ok,head,word⟩

theorem extension (R : Reader) (fallback : Input) :
    ∃U : Decoder.Reader,∀x,U.value x=(R.value x).getD fallback := by
  let P (n : ℕ):=R.coeff*(n+1)^R.degree
  let T (n : ℕ):=P n+1+fee fallback (n+P n)
  have pp : PolyBound P:=(PolyBound.constant R.coeff).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow _)
  have bound : PolyBound T:=(pp.add (PolyBound.constant 1)).add
    ((((PolyBound.constant 2).mul (PolyBound.identity.add pp)).add (PolyBound.constant (2*fallback.1))).add (PolyBound.constant 12))
  obtain ⟨a,d,upper⟩:=bound
  refine ⟨⟨call R.device R.port (warm (sanitize fallback)),slot R.port (port 1),fun x=>(R.value x).getD fallback,a,d,?_⟩,fun _=>rfl⟩
  intro x
  have read_ : At R.device R.port x (coded (R.value x)) (P x.1):=R.reads x
  obtain ⟨t,le,ok,head,word⟩:=thenAt read_ (cleaned fallback (R.value x))
  have cost : fee fallback (coded (R.value x)).1≤fee fallback (x.1+P x.1) := by
    unfold fee;gcongr;exact size read_
  exact ⟨t,(le.trans (Nat.add_le_add_left cost _)).trans (upper x.1),ok,head,word⟩

end Paper7.CircuitLanguages.Preparation.Decoder.Optional
#print axioms Paper7.CircuitLanguages.Preparation.Decoder.Optional.extension
