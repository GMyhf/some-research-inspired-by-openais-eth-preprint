import Paper7.CircuitOracleThinRequest
import Paper7.CircuitOracleThinCountWidth
import Paper7.CircuitOracleThinCountBase

/-! Complete the dynamically indexed address on an ordinary output
tape. The preserved packet includes the genuine clock zeros; the
measured and decoded width determines every additional growth zero. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount
open CountBank Preparation ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def appendGrowth : Stmt Bool 13 := (ThinQuery.times 4).seq ((Stmt.inc 6).seq (lift ExpCounter.code))
def growFee (v : ℕ) := 1+4*(7*v+2)+(1+((10*2^(4*v)+5)*(4*v)+2+3*2^(4*v)))

theorem grown (v : ℕ) (out : Word) : ∃t≤growFee v,∃s,
    Does appendGrowth (bank 0 v 0 (empty out)) t s ∧ s.out=out++List.replicate (2^(4*v)) false := by
  let b:=empty out
  let s:=bank 0 v 0 b
  have mult:=ThinQuery.copies s 4 rfl rfl
  let d:=s.set 2 (4*v)
  have I : Does (.inc 6) d 1 (d.set 6 (d.reg 6+1)) := Does.inc ..
  have eq : d.set 6 (d.reg 6+1)=bank 0 v 0 (ExpCounter.frame b (4*v) 1) := by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [d,s,b,bank,outer,empty,Placement.fill,layout,ExpCounter.frame,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [eq] at I
  obtain ⟨t,le,P⟩:=ExpCounter.written b (4*v)
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_left le _) _,_,Does.seq mult (Does.seq I (placed P 0 v 0)),rfl⟩

def addressCode : Piece 13 := (WidthReader.parser.thenDo (.ofCode (scan some (fun _=>false)))).thenDo (.arith appendGrowth)
def addressFee (v p : ℕ) := WidthReader.price v (Fields.width v)+1+p+1+growFee v

theorem address_ (v : ℕ) (x : Word) (A : Word→Bool) :
    let q:=Fields.word (Tagged.pairWord (BinaryLength.digits v) x)
    ∃d : Data 13,Runs addressCode q A Data.empty d (addressFee v x.length) ∧ d.word=x++List.replicate (2^(4*v)) false := by
  let z:=BinaryLength.digits v
  let l:=Fields.unary z.length++z
  let q:=Fields.word (l++x)
  have pos : l.length=2*z.length+1 := by simp [l,Fields.unary];omega
  have media : Tagged.pairWord z x=l++x := by simp only [Tagged.pairWord,l,List.append_assoc]
  have digits : z.length=Fields.width v := CircuitEncoding.Code.field_length ..
  have D:=WidthReader.computed v x A
  change Runs WidthReader.parser (Fields.word (Tagged.pairWord z x)) A Data.empty
    (WidthReader.data (2*z.length+1) v 0) (WidthReader.price v z.length) at D
  rw [media,←pos,Suffix.decoded_boundary,digits] at D
  have C:=ThinQuery.copied l x A (bank 0 v 0 (empty [])).reg []
  rw [List.nil_append] at C
  obtain ⟨t,le,s,P,word⟩:=grown v x
  have last:=run_more (run_arith q A ((l.length:ℤ)+x.length) P) le
  exact ⟨_,media ▸ run_join (run_join D C) last,word⟩

def device (H : WidthMachine.Computes w) := Preparation.call (tagged H) (widthPort H) (warm addressCode)
def filePort (H : WidthMachine.Computes w) : Fin (device H).k := Preparation.slot (widthPort H) (port 13)
def oneTime (H : WidthMachine.Computes w) (s p : ℕ) := let v:=ThinInput.value w 0 s
  tagFee H s p+1+(addressFee v p+(p+2^(4*v))+4)

set_option maxRecDepth 12000 in
theorem full_address (H : WidthMachine.Computes w) (z tail : Word) :
    let p:=packetWord z tail
    let x:=Fields.word p
    let v:=ThinInput.value w 0 z.length
    ∃t≤oneTime H z.length p.length,let C:=WordSimulation.MultiTape.run (device H).machine ((device H).initial x) t
      (device H).stopped C ∧ C.head (filePort H)=0 ∧ ∀j b,C.tape (filePort H) j b=
        RawWriter.sourceCell (Fields.word (p++List.replicate (2^(4*v)) false)) j b := by
  let p:=packetWord z tail
  let x:=Fields.word p
  let v:=ThinInput.value w 0 z.length
  let y:=Fields.word (Tagged.pairWord (BinaryLength.digits v) p)
  obtain ⟨t,le,stop,head,word⟩:=computed H z tail
  obtain ⟨d,path,bytes⟩:=address_ v p (fun _=>false)
  obtain ⟨u,lu,done,zero,output⟩:=warmed path
  rw [bytes,List.length_append,List.length_replicate] at lu
  obtain ⟨a,la,halt,view,_⟩:=postcall (tagged H) (warm addressCode) (widthPort H) x y t u stop head word done
  obtain ⟨rh,rt⟩:=view (port 13)
  rw [bytes] at output
  have bound : a≤oneTime H z.length p.length := (la.trans (Nat.add_le_add (Nat.add_le_add_right le 1) lu))
  exact ⟨a,bound,halt,rh.trans zero,fun j b=>(congrArg (fun m=>m j b) rt).trans (output j b)⟩

end Paper7.CircuitLanguages.Relativized.Counter.ThinCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.full_address
