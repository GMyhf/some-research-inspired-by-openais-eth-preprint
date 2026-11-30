import Paper7.CircuitRaceFirstHome
import Paper7.CircuitRaceListMap

set_option maxRecDepth 10000
namespace Paper7.CircuitRace.FirstRecord
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files
open Scratch.Map (pairs record)

theorem copy_record (xs l tail text:Word):
    let q:=l++record xs++tail
    travel (state q text l.length text.length marker)
      (state q (text++xs) (l.length+2*xs.length) (((text++xs).length:ℤ)-1) back) (2*xs.length+1):=by
  dsimp only
  induction xs generalizing l text with
  | nil=>simpa [record,pairs] using marker_end l tail text
  | cons b xs ih=>
    let q:=l++record (b::xs)++tail
    have first:travel (state q text l.length text.length marker)
        (state q text (l.length+1) text.length bit) 1:=by
      simpa only [q,record,pairs,List.flatMap_cons,List.cons_append,List.nil_append,List.append_assoc]
        using marker_true l (b::(record xs++tail)) text text.length
    have second:travel (state q text (l.length+1) text.length bit)
        (state q (text++[b]) (l.length+2) (text++[b]).length marker) 1:=by
      simpa only [q,record,pairs,List.flatMap_cons,List.cons_append,List.nil_append,List.append_assoc,
        List.length_append,List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,
        show (1:ℤ)+1=2 from rfl,add_assoc]
        using copy_bit (l++[true]) (record xs++tail) text b
    have after_:travel (state q (text++[b]) (l.length+2) (text++[b]).length marker)
        (state q (text++b::xs) (l.length+2+2*xs.length) (((text++b::xs).length:ℤ)-1) back)
        (2*xs.length+1):=by
      simpa only [q,record,pairs,List.flatMap_cons,List.cons_append,List.nil_append,List.append_assoc,
        List.length_append,List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
        using ih (l++[true,b]) (text++[b])
    have all:=join (join first second) after_
    have pos:(l.length:ℤ)+2+2*xs.length=(l.length:ℤ)+2*((xs.length+1:ℕ):ℤ):=by push_cast;ring
    rw [pos] at all
    have cost:1+1+(2*xs.length+1)=2*(xs.length+1)+1:=by omega
    rw [cost] at all
    exact all

theorem skip_blanks (m:ℕ) (l tail text:Word) (j:ℤ):
    let q:=l++List.replicate m false++tail
    travel (state q text l.length j skip) (state q text (l.length+m) j skip) m:=by
  dsimp only
  induction m generalizing l with
  | zero=>simp only [Nat.cast_zero,add_zero];rfl
  | succ m ih=>
    let q:=l++List.replicate (m+1) false++tail
    have first:travel (state q text l.length j skip) (state q text (l.length+1) j skip) 1:=by
      simpa only [q,List.replicate_succ,List.append_assoc,List.cons_append] using skip_false l (List.replicate m false++tail) text j
    have rest:travel (state q text (l.length+1) j skip) (state q text (l.length+1+m) j skip) m:=by
      simpa only [q,List.replicate_succ,List.cons_append,List.nil_append,List.append_assoc,List.length_append,
        List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one] using ih (l++[false])
    have all:=join first rest
    have pos:(l.length:ℤ)+1+m=(l.length:ℤ)+(m+1:ℕ):=by push_cast;omega
    rw [pos,show 1+m=m+1 by omega] at all
    exact all

structure Request where
  leading:ℕ
  value:Word
  tail:Word
  nonempty:value≠[]

def Request.source (r:Request):Word:=List.replicate r.leading false++record r.value++r.tail

theorem execution (r:Request):
    let q:=r.source
    travel (state q [] 0 0 skip)
      (state q r.value (r.leading+2*r.value.length) 0 stop) (r.leading+3*r.value.length+3):=by
  let l:=List.replicate r.leading false
  have first:travel (state r.source [] 0 0 skip) (state r.source [] r.leading 0 skip) r.leading:=by
    simpa only [Request.source,List.append_assoc,List.nil_append,List.length_nil,Nat.cast_zero,zero_add]
      using skip_blanks r.leading [] (record r.value++r.tail) [] 0
  have next:travel (state r.source [] r.leading 0 skip) (state r.source [] r.leading 0 marker) 1:=by
    obtain ⟨b,xs,eq⟩:=List.exists_cons_of_ne_nil r.nonempty
    have h:=activate l (b::(record xs++r.tail)) [] 0
    simpa only [Request.source,eq,record,pairs,List.flatMap_cons,List.cons_append,List.nil_append,
      List.append_assoc,l,List.length_replicate] using h
  have copy:=copy_record r.value l r.tail []
  simp only [List.nil_append,List.length_nil,Nat.cast_zero,l,List.length_replicate] at copy
  have last:=homed r.source r.value ((r.leading:ℤ)+2*r.value.length)
  have all:=join (join (join first next) copy) last
  rw [show r.leading+1+(2*r.value.length+1)+(r.value.length+1)=r.leading+3*r.value.length+3 by omega] at all
  exact all

theorem computes:Computes Request.source Request.value:=by
  refine ⟨device,output,4,1,?_⟩;intro r
  let t:=r.leading+3*r.value.length+3
  have path:=execution r
  dsimp only at path
  unfold travel at path
  rw [←original] at path
  have final:=final_cells r.source r.value ((r.leading:ℤ)+2*r.value.length)
  have done:let C:=run device.machine (device.initial (Fields.word r.source)) t
      device.stopped C ∧ C.head output=0 ∧ ∀z b,C.tape output z b=Relativized.RawWriter.sourceCell (Fields.word r.value) z b:=by
    rw [path];exact ⟨halted ..,final⟩
  have size:r.source.length=r.leading+(2*r.value.length+1)+r.tail.length:=by
    simp only [Request.source,List.length_append,List.length_replicate,record,List.length_append,
      Scratch.Map.pairs_size,List.length_cons,List.length_nil]
  have clock:t≤4*(r.source.length+1)^1:=by rw [pow_one,size];dsimp only [t];omega
  exact ⟨t,clock,space_mono (FileCall.from_clock _ _ _ _ t done) clock⟩

end Paper7.CircuitRace.FirstRecord
#print axioms Paper7.CircuitRace.FirstRecord.computes
