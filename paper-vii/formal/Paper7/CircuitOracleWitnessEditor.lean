import Paper7.CircuitOracleWitnessEditorMedia
import Paper7.WordMultiTapeRewindWindow

namespace Paper7.CircuitLanguages.Relativized.WitnessEditor
open WordSimulation.MultiTape Counter
open WordSimulation (bits bitWord bitWord_bits)

abbrev PC:=Fin 16
abbrev Key:=Query 4 3 2
def glyph (p : PC):Fin 4→Bool:=bits (BitVec.ofFin p : BitVec 4)
def sense (v : Key→Bool):PC:=(bitWord (v ∘ Sum.inl)).toFin
structure Edit where
  dest : PC
  input : Move
  query : Move
  output : Move
  cell : Option Bool:=none
  answer : Option Bool:=none

inductive Op where
  | stop
  | local_ (edit : Edit)
  | submit (no yes : Edit)

def route (p : PC) (occupied bit queryPresent answerPresent : Bool):Op:=match p.val with
  | 0=>if occupied then if bit then .local_ ⟨1,.right,.stay,.stay,none,none⟩ else .local_ ⟨2,.right,.left,.stay,none,none⟩ else .stop
  | 1=>.local_ ⟨0,.right,.right,.stay,some bit,none⟩
  | 2=>if queryPresent then .local_ ⟨2,.stay,.left,.stay,none,none⟩ else .local_ ⟨3,.stay,.right,.stay,none,none⟩
  | 3=>if occupied then if bit then .local_ ⟨4,.right,.right,.stay,none,none⟩ else .local_ ⟨3,.right,.right,.stay,none,none⟩
        else .local_ ⟨8,.stay,.stay,.left,none,none⟩
  | 4=>.local_ ⟨5,.stay,.stay,.stay,some false,none⟩
  | 5=>.submit ⟨6,.stay,.left,.right,some true,some true⟩ ⟨3,.right,.right,.right,none,some false⟩
  | 6=>.local_ ⟨7,.stay,.right,.stay,some false,none⟩
  | 7=>.local_ ⟨3,.right,.right,.stay,none,none⟩
  | 8=>if answerPresent then .local_ ⟨8,.stay,.stay,.left,none,none⟩ else .local_ ⟨9,.stay,.stay,.right,none,none⟩
  | _=>.stop

def action (v : Key→Bool) (e : Edit):Action 4 3 2:=
  ⟨glyph e.dest,fun i h=>if i=0 then v (.inr (i,h)) else
    (if i=1 then e.cell else e.answer).elim (v (.inr (i,h))) (fun b=>glyphBit b h),
    fun i=>if i=0 then e.input.code else if i=1 then e.query.code else e.output.code⟩
def command (v : Key→Bool):Op→Command 4 3
  | .stop=>.halt | .local_ e=>.localOp (action v e) | .submit a b=>.ask (action v a) (action v b)
def fetch (v : Key→Bool):=command v (route (sense v) (v (.inr (0,1))) (v (.inr (0,0))) (v (.inr (1,1))) (v (.inr (2,1))))
def machine : Relativized.Machine 4 3:=⟨Vector.ofFn (fun j=>fetch (decodeKey j)),1,by decide,glyph 0,0⟩

def frame (x q o : Word) (p : PC) (i j h : ℤ):Config 4 3 2:=
  ⟨glyph p,Preparation.PairMedia.heads i j h,fun r=>if r=0 then media x else if r=1 then media q else media o⟩
def fetched (x q o : Word) (p : PC) (i j h : ℤ):=route p (media x i 1) (media x i 0) (media q j 1) (media o h 1)

theorem lookup (x q o : Word) (p : PC) (i j h : ℤ):let C:=frame x q o p i j h
    machine.command C=command (read C) (fetched x q o p i j h):=by
  dsimp only
  let C:=frame x q o p i j h
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn,decode_code]
  have mode:sense (read C)=p:=by change (bitWord (bits (BitVec.ofFin p) : Fin 4→Bool)).toFin=p;rw [bitWord_bits,BitVec.toFin_ofFin]
  rw [fetch,mode];rfl

theorem applied (x q o q' o' : Word) (p : PC) (i j h : ℤ) (e : Edit)
    (qw:Written q q' j e.cell) (ow:Written o o' h e.answer):let C:=frame x q o p i j h
    applyAction (action (read C) e) C=frame x q' o' e.dest (e.input.int i) (e.query.int j) (e.output.int h):=by
  apply ReductionLanguages.config_ext
  · rfl
  · funext r;fin_cases r <;>rfl
  · funext r z b;fin_cases r
    · exact Streams.keep_cell _ _ _ _
    · exact qw z b
    · exact ow z b

theorem moved (A : Word→Bool) (t : ℕ) (x q o q' o' : Word) (p : PC) (i j h : ℤ) (e : Edit)
    (which:fetched x q o p i j h=.local_ e) (qw:Written q q' j e.cell) (ow:Written o o' h e.answer):
    machine.tick A t (frame x q o p i j h)=frame x q' o' e.dest (e.input.int i) (e.query.int j) (e.output.int h):=by
  rw [Machine.tick,lookup,which];exact applied _ _ _ _ _ _ _ _ _ _ qw ow

theorem submitted_word (x q o : Word) (p : PC) (i j h : ℤ) (elapsed : ℕ) (room:q.length≤elapsed):
    machine.scan (frame x q o p i j h) 0 elapsed=q:=by
  let C:=frame x q o p i j h
  have final_:C.tape machine.port ((0+q.length:ℕ):ℤ) 1=false:=by simpa only [Nat.zero_add] using right_blank q
  rw [←Nat.add_sub_of_le room,Machine.scan_blank _ _ 0 _ _ final_]
  have eq:=RawWriter.scan_ofFn machine C 0 q.length (fun a : Fin q.length=>q[a.val])
    (fun a=>by rw [Nat.zero_add];exact (observes q _ a.isLt).1) (fun a=>by rw [Nat.zero_add];exact (observes q _ a.isLt).2)
  simpa only [List.ofFn_getElem] using eq

theorem initial (x : Word):machine.initial (Fields.word x)=frame x [] [] 0 0 0 0:=by
  apply ReductionLanguages.config_ext
  · rfl
  · funext i;fin_cases i <;>rfl
  · funext i z h
    rw [show (frame x [] [] 0 0 0 0).tape i z h=(if i=0 then media x else if i=1 then media [] else media []) z h from rfl]
    by_cases src:i=0
    · subst i;rw [if_pos rfl,media,Preparation.output_cells]
      simp [Machine.initial,WordSimulation.MultiTape.initial,initialCell,Machine.source,seedValue,RawWriter.sourceCell,Fields.word]
      split_ifs <;>simp_all
    · simp only [if_neg src,ite_self]
      simp [media,outTape,Machine.initial,WordSimulation.MultiTape.initial,initialCell,Machine.source,seedValue,src]

end Paper7.CircuitLanguages.Relativized.WitnessEditor
#print axioms Paper7.CircuitLanguages.Relativized.WitnessEditor.submitted_word
