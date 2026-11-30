import Paper7.CircuitLanguagePairMedia
import Paper7.QuadraticVerifierPhysicalOutputWord

namespace Paper7.CircuitBlocks.Boundary.EntryExtract
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Relativized CircuitLanguages.Relativized.Counter CircuitLanguages.Preparation
open PairMedia

abbrev Cell:=ℤ→Fin 2→Bool
def mark (on_:Bool):Cell:=fun z h=>on_ && decide (z=0 ∧ h=0)

def state (src:Cell) (out:List Bool) (pc:Fin 6) (a b c:ℤ) (on_:Bool):Config 6 3 2:=
  ⟨glyph pc,heads a b c,fun i=>if i=0 then src else if i=1 then mark on_ else outTape out.reverse⟩

def route_ (pc:Fin 6) (source origin_ occupied:Bool):Option Edit:=
  if pc=0 then some ⟨1,.right,.stay,.stay,none⟩ else
  if pc=1 then if source then some ⟨1,.right,.right,.stay,none⟩ else some ⟨2,.right,.stay,.stay,none⟩ else
  if pc=2 then if origin_ then some ⟨3,.stay,.stay,.left,none⟩ else some ⟨2,.right,.left,.right,some source⟩ else
  if pc=3 then if occupied then some ⟨3,.stay,.stay,.left,none⟩ else some ⟨4,.stay,.stay,.right,none⟩ else none

def install (v:Key→Bool) (e:Edit):Action 6 3 2:=
  let x:=action v e
  {x with write:=fun i h=>if sense v=0 ∧ i=1 ∧ h=0 then true else x.write i h}
def op (v:Key→Bool):Option (Action 6 3 2):=
  (route_ (sense v) (v (.inr (0,0))) (v (.inr (1,0))) (v (.inr (2,1)))).map (install v)
def device:WordSimulation.MultiTape.Machine 6 3 2:=⟨Vector.ofFn (fun i=>op (decodeKey i))⟩
def test (src:Cell) (out:List Bool) (pc:Fin 6) (a b c:ℤ) (on_:Bool):Option Edit:=
  route_ pc (src a 0) (mark on_ b 0) (outTape out.reverse c 1)

theorem phase (src:Cell) (out:List Bool) (pc:Fin 6) (a b c:ℤ) (on_:Bool):
    sense (read (state src out pc a b c on_))=pc:=by
  fin_cases pc <;>simp +decide [state,sense,glyph,WordSimulation.MultiTape.read]
theorem decoded (src:Cell) (out:List Bool) (pc:Fin 6) (a b c:ℤ) (on_:Bool):
    let C:=state src out pc a b c on_
    device.table[WordSimulation.MultiTape.code (read C)]=(test src out pc a b c on_).map (install (read C)):=by
  let C:=state src out pc a b c on_
  change (Vector.ofFn _)[(WordSimulation.MultiTape.code (read C)).val]=_
  rw [Vector.getElem_ofFn];apply (congrArg op (decode_code (read C))).trans
  unfold op;rw [phase];rfl

theorem applied_ (src:Cell) (out:List Bool) (pc:Fin 6) (a b c:ℤ) (on_:Bool) (e:Edit) (origin:pc=0→b=0)
    (append:∀bit,e.bit=some bit→c=out.length):
    let C:=state src out pc a b c on_
    applyAction (install (read C) e) C=state src (PairMedia.extend out e.bit) e.pc (e.x.int a) (e.y.int b) (e.z.int c) (on_ || decide (pc=0)):=by
  let C:=state src out pc a b c on_
  have md:sense (read C)=pc:=phase ..
  apply ReductionLanguages.config_ext
  · rfl
  · funext i;fin_cases i <;>rfl
  · funext i z h;fin_cases i
    · change (if z=a then (if sense (read C)=0 ∧ (0:Fin 3)=1 ∧ h=0 then true else src a h) else src z h)=src z h
      simp only [show (0:Fin 3)≠1 by decide,false_and,and_false,if_false];exact Streams.keep_cell _ _ _ _
    · change (if z=b then (if sense (read C)=0 ∧ (1:Fin 3)=1 ∧ h=0 then true else mark on_ b h) else mark on_ z h)=mark (on_ || decide (pc=0)) z h
      rw [md];by_cases first:pc=0
      · have base:=origin first;subst b;by_cases hz:z=0 <;>by_cases hh:h=0 <;>simp [first,hz,hh,mark]
      · simp only [first,false_and,if_false,decide_false,Bool.or_false];exact Streams.keep_cell _ _ _ _
    · change (if z=c then (if sense (read C)=0 ∧ (2:Fin 3)=1 ∧ h=0 then true else
          match e.bit with | none=>outTape out.reverse c h | some bit=>if h=0 then bit else true) else outTape out.reverse z h)=outTape (PairMedia.extend out e.bit).reverse z h
      simp only [show (2:Fin 3)≠1 by decide,false_and,and_false,if_false]
      cases tag:e.bit with
      | none=>exact Streams.keep_cell _ _ _ _
      | some bit=>rw [append bit tag];simp [PairMedia.extend,outTape]

theorem tick_ (src:Cell) (out:List Bool) (pc:Fin 6) (a b c:ℤ) (on_:Bool) (e:Edit) (selected:test src out pc a b c on_=some e)
    (origin:pc=0→b=0) (append:∀bit,e.bit=some bit→c=out.length):
    WordSimulation.MultiTape.step device (state src out pc a b c on_)=
    state src (PairMedia.extend out e.bit) e.pc (e.x.int a) (e.y.int b) (e.z.int c) (on_ || decide (pc=0)):=by
  unfold WordSimulation.MultiTape.step result;rw [decoded,selected];exact applied_ src out pc a b c on_ e origin append

end Paper7.CircuitBlocks.Boundary.EntryExtract
#print axioms Paper7.CircuitBlocks.Boundary.EntryExtract.tick_

