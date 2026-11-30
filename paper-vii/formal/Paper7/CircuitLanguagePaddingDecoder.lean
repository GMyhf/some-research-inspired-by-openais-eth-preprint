import Paper7.CircuitLanguagePaddingMeaning
import Paper7.CircuitLanguagePaddingScans

/-! The physical decoder recovers the candidate binary prefix,
checks every suffix digit, rewinds the actual original input tape
and emits the validity bit followed by the accepted prefix. -/
namespace Paper7.CircuitLanguages.Preparation.Padded
open Relativized Counter CountBank ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def guarded := Control.choose (fun s : Snap 13=>s.zero 6)
  ((Piece.write [true]).thenDo (.ofCode (readPrefix 7 true))) (.write [false])
def verifySize (k : ℕ) := (((checkSize k).thenDo (.ofCode (readPrefix 10 false))).thenDo (.ofCode inspect)).thenDo (.ofCode (Counter.rewind 12))
def decode (k : ℕ) := (verifySize k).thenDo guarded
def scanFee (k n : ℕ) := shapeFee k n+4*n+16
def decodeFee (k n : ℕ) := scanFee k n+(n+1)+4

theorem decoded_run (k : ℕ) (x : Input) (A : Word→Bool) :
    ∃s : Data 13,Runs (decode k) x A Data.empty s (scanFee k x.1) ∧
      s.word=Fields.bits (Decoder.Optional.coded (Padding.get k x)) := by
  let n:=x.1
  let m:=Padding.originalLength k n
  let l:=front k x
  let tail_:=tail k x
  let err:=Padding.height k m-n
  let src:=checked m m err m n []
  let a:=src.set 10 0
  let b:=a.set 6 (err+tail_.count true)
  let last : Data 13:=⟨n,b.reg,[]⟩
  let start:=rewound last 12 n
  let j:=discrepancy k x
  have len : l.length=m:=front_length k x
  have original : l++tail_=Fields.bits x:=join_ k x
  have pair : Fields.word (l++tail_)=x:=original ▸ Fields.word_bits x
  have siz : (l++tail_).length=n:=original ▸ List.length_ofFn
  have mn : m≤n:=Padding.low_le k n
  have sn : l.length+tail_.length=n:=by simpa only [List.length_append] using siz
  have left : src.reg 10=l.length:=len.symm
  have first:=prefix_run src 10 false [] l tail_ [] A left
  simp only [List.nil_append,List.length_nil,Nat.cast_zero,retain,Bool.false_eq_true,if_false,pair] at first
  have second:=suffix_run a l tail_ [] A
  rw [pair,siz] at second
  have clock : last.regs 12=n:=rfl
  have retreat:=rewind_end x A last 12
  rw [clock] at retreat
  have back : Runs (.ofCode (Counter.rewind 12)) x A last start n:=⟨(0:Fin 1),retreat⟩
  have ready:=run_join (run_join (run_join (shaped k x A) first) second) back
  have origin : start.cursor=0:=by change (n:ℤ)-n=0;omega
  have flag : start.regs 6=j:=rfl
  have amount : start.regs 7=m:=rfl
  have raw := run_write [true] x A start
  let pick : Wide:=⟨start.regs,[true]⟩
  have select:=prefix_run pick 7 true [] l tail_ [true] A (amount.trans len.symm)
  simp only [List.nil_append,List.length_nil,Nat.cast_zero,retain,if_true,pair,List.singleton_append] at select
  have startEq : {start with word:=start.word++[true]}=⟨0,pick.reg,[true]⟩:=by
    change (⟨start.cursor,start.regs,[true]⟩:Data 13)=_;rw [origin]
  rw [startEq] at raw
  rw [decoded,Fields.bits_word]
  by_cases good:j=0
  · have choose : Control.guardAt (fun s : Snap 13=>s.zero 6) x start=true := by
      change decide (start.regs 6=0)=true;rw [flag,good];rfl
    have call:=Control.chosen_yes _ ((Piece.write [true]).thenDo (.ofCode (readPrefix 7 true))) (.write [false]) x A start _ choose (run_join raw select)
    refine ⟨_,run_more (run_join ready call) ?_,?_⟩
    · change shapeFee k n+1+l.length+1+tail_.length+1+n+1+(1+(2+1+l.length))≤shapeFee k n+4*n+16;omega
    · rw [if_pos good]
  · have choose : Control.guardAt (fun s : Snap 13=>s.zero 6) x start=false := by
      change decide (start.regs 6=0)=false;simp [flag,good]
    have call:=Control.chosen_no _ ((Piece.write [true]).thenDo (.ofCode (readPrefix 7 true))) (.write [false]) x A start _ choose (run_write [false] x A start)
    refine ⟨_,run_more (run_join ready call) ?_,?_⟩
    · change shapeFee k n+1+l.length+1+tail_.length+1+n+1+(1+2)≤shapeFee k n+4*n+16;omega
    · rw [if_neg good];rfl

theorem optional_print (k : ℕ) :
    PrintsWithin (warm (decode k)) (port 13) (fun x=>Decoder.Optional.coded (Padding.get k x)) (decodeFee k) := by
  apply compiled_print (decode k) _ (scanFee k) (fun n=>n+1)
  · exact fun x=>decoded_run k x _
  · intro x;rw [decoded];split
    · change (true::front k x).length≤_;rw [List.length_cons,front_length];exact Nat.add_le_add_right (Padding.low_le ..) _
    · change 1≤x.1+1;omega

end Paper7.CircuitLanguages.Preparation.Padded
#print axioms Paper7.CircuitLanguages.Preparation.Padded.optional_print
