import Paper7.CircuitLanguageOrdinaryPrinter
import Paper7.CircuitOracleCountStreamsErase

/-! A three-tape ordinary copier for a pair of independent binary
words. Source heads and output position are explicit signed integers.
The only writes occur at the next unused output cell. -/
namespace Paper7.CircuitLanguages.Preparation.PairMedia
open Relativized Counter WordSimulation.MultiTape

abbrev Key := Query 6 3 2
def glyph (pc : Fin 6) (i : Fin 6) := decide (i=pc)
def sense (v : Key→Bool) : Fin 6 := if v (.inl 0) then 0 else if v (.inl 1) then 1 else
  if v (.inl 2) then 2 else if v (.inl 3) then 3 else if v (.inl 4) then 4 else 5

structure Edit where
  pc : Fin 6
  x : Move
  y : Move
  z : Move
  bit : Option Bool

def route (pc : Fin 6) (xp xv yp yv zp : Bool) : Option Edit :=
  if pc=0 then if xp then some ⟨0,.right,.stay,.right,some true⟩ else some ⟨1,.left,.stay,.right,some false⟩
  else if pc=1 then if xp then some ⟨1,.left,.stay,.stay,none⟩ else some ⟨2,.right,.stay,.stay,none⟩
  else if pc=2 then if xp then some ⟨2,.right,.stay,.right,some xv⟩ else some ⟨3,.stay,.stay,.stay,none⟩
  else if pc=3 then if yp then some ⟨3,.stay,.right,.right,some yv⟩ else some ⟨4,.stay,.stay,.left,none⟩
  else if pc=4 then if zp then some ⟨4,.stay,.stay,.left,none⟩ else some ⟨5,.stay,.stay,.right,none⟩
  else none

def heads (x y z : ℤ) (i : Fin 3) := if i=0 then x else if i=1 then y else z
def media (x y out : Word) (i : Fin 3) := if i=0 then RawWriter.sourceCell (Fields.word x)
  else if i=1 then RawWriter.sourceCell (Fields.word y) else outTape out.reverse

def frame (x y out : Word) (p : Fin 6) (i j ℓ : ℤ) : Config 6 3 2 := ⟨glyph p,heads i j ℓ,media x y out⟩

def action (v : Key→Bool) (e : Edit) : Action 6 3 2 :=
  ⟨glyph e.pc,fun j h=>if j=2 then match e.bit with
    | none=>v (.inr (j,h)) | some b=>if h=0 then b else true
    else v (.inr (j,h)),fun j=>if j=0 then e.x.code else if j=1 then e.y.code else e.z.code⟩

def next (v : Key→Bool) := (route (sense v) (v (.inr (0,1))) (v (.inr (0,0)))
  (v (.inr (1,1))) (v (.inr (1,0))) (v (.inr (2,1)))).map (action v)
def machine : WordSimulation.MultiTape.Machine 6 3 2 := ⟨Vector.ofFn (fun i=>next (decodeKey i))⟩

def extend (out : Word) (b : Option Bool) := match b with | none=>out | some v=>out++[v]
def choice (x y out : Word) (p : Fin 6) (i j ℓ : ℤ) := route p
  (RawWriter.sourceCell (Fields.word x) i 1) (RawWriter.sourceCell (Fields.word x) i 0)
  (RawWriter.sourceCell (Fields.word y) j 1) (RawWriter.sourceCell (Fields.word y) j 0) (outTape out.reverse ℓ 1)

theorem table (x y out : Word) (p : Fin 6) (i j ℓ : ℤ) : let C:=frame x y out p i j ℓ
    machine.table[WordSimulation.MultiTape.code (WordSimulation.MultiTape.read C)]=
      (choice x y out p i j ℓ).map (action (WordSimulation.MultiTape.read C)) := by
  dsimp only
  let C := frame x y out p i j ℓ
  change (Vector.ofFn _)[(WordSimulation.MultiTape.code (WordSimulation.MultiTape.read C)).val]=_
  rw [Vector.getElem_ofFn]
  have eq := congrArg next (decode_code (WordSimulation.MultiTape.read C))
  apply eq.trans
  have real_ : sense (WordSimulation.MultiTape.read C)=p := by
    fin_cases p <;> simp +decide [C,sense,WordSimulation.MultiTape.read,frame,glyph]
  rw [next,real_]
  rfl

theorem applied (x y out : Word) (p : Fin 6) (i j ℓ : ℤ) (e : Edit) (append : ∀b,e.bit=some b→ℓ=out.length) :
    let C:=frame x y out p i j ℓ
    applyAction (action (WordSimulation.MultiTape.read C) e) C=
      frame x y (extend out e.bit) e.pc (e.x.int i) (e.y.int j) (e.z.int ℓ) := by
  apply ReductionLanguages.config_ext
  · rfl
  · funext z;fin_cases z <;> rfl
  · funext d z h
    fin_cases d
    · exact Streams.keep_cell _ _ _ _
    · exact Streams.keep_cell _ _ _ _
    · change (if z=ℓ then (match e.bit with | none=>outTape out.reverse ℓ h | some b=>if h=0 then b else true)
                else outTape out.reverse z h)=outTape (extend out e.bit).reverse z h
      cases bit : e.bit with
      | none=>exact Streams.keep_cell _ _ _ _
      | some b=>rw [append b bit];simp [extend,outTape]

theorem one (x y out : Word) (p : Fin 6) (i j ℓ : ℤ) (e : Edit) (op : choice x y out p i j ℓ=some e)
    (append : ∀b,e.bit=some b→ℓ=out.length) : WordSimulation.MultiTape.step machine (frame x y out p i j ℓ)=
      frame x y (extend out e.bit) e.pc (e.x.int i) (e.y.int j) (e.z.int ℓ) := by
  unfold WordSimulation.MultiTape.step result
  rw [table,op]
  exact applied x y out p i j ℓ e append

end Paper7.CircuitLanguages.Preparation.PairMedia
#print axioms Paper7.CircuitLanguages.Preparation.PairMedia.one
