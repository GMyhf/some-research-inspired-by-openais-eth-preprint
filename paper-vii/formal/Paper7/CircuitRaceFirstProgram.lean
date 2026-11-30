import Paper7.CircuitRaceInitial
import Paper7.CircuitLanguageScratchFiles

/-! A five-phase ordinary two-tape reader skips empty records and
copies the first nonempty framed record, then rewinds its real output.
Every input bit and record delimiter is read on the source tape. -/
namespace Paper7.CircuitRace.FirstRecord
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open FiniteControl Scratch
open Scratch.Map (externalAt files ex_move ex_write raw_here)
abbrev Word:=List Bool
abbrev Pc:=Fin 5
abbrev skip:Pc:=0
abbrev marker:Pc:=1
abbrev bit:Pc:=2
abbrev back:Pc:=3
abbrev stop:Pc:=4

def emit (pc:Pc) (v:Fin 2→Fin 2→Bool) (a:Changes (Fin 2)):Event (Fin 2) 4 0 :=
  ⟨pc,Fin.elim0,fun i b=>(a.put i).elim (v i b) (fun g=>g b),a.mov⟩
def command:Program (Fin 2) 4 0:=fun pc _ v=>
  let go:=fun p x y=>some (emit p v (Scratch.Map.external x y))
  if pc=skip then
    if v 0 1 then if v 0 0 then go marker 1 1 else go skip 2 1 else go back 1 0
  else if pc=marker then
    if v 0 1 && v 0 0 then go bit 2 1 else go back 1 0
  else if pc=bit then
    if v 0 1 then some (emit marker v (Scratch.Map.external 2 2 (some (v 0 0)))) else go back 1 0
  else if pc=back then
    if v 1 1 then go back 1 0 else go stop 1 2
  else none
def device:Decider:=⟨5,2,FiniteControl.machine (.refl _) command,registers skip Fin.elim0,0⟩
abbrev output:Fin device.k:=⟨1,by decide⟩
def state (q text:Word) (i j:ℤ) (pc:Pc):State (Fin 2) 4 0:=⟨pc,Fin.elim0,externalAt q text i j⟩
def travel (s t:State (Fin 2) 4 0) (n:ℕ):Prop:=
  run device.machine (placed (.refl _) s) n=placed (.refl _) t

theorem join {s t u:State (Fin 2) 4 0} (a:travel s t n) (b:travel t u m):travel s u (n+m):=by
  unfold travel at *;rw [Sequential.run_add,a,b]

theorem moved (pc next:Pc) (s:Store (Fin 2)) (a:Changes (Fin 2))
    (yes:command pc Fin.elim0 (scanned s)=some (emit next (scanned s) a)):
    travel ⟨pc,Fin.elim0,s⟩ ⟨next,Fin.elim0,change s a⟩ 1:=by
  have h:=FiniteControl.one (Equiv.refl (Fin 2)) command (s:=⟨pc,Fin.elim0,s⟩) yes
  exact h

theorem skip_false (l tail text:Word) (j:ℤ):
    let q:=l++false::tail
    travel (state q text l.length j skip) (state q text (l.length+1) j skip) 1:=by
  let q:=l++false::tail;let s:=externalAt q text l.length j
  have h:=raw_here l tail false
  have v0:scanned s 0 0=false:=h.1
  have v1:scanned s 0 1=true:=h.2
  have op:command skip Fin.elim0 (scanned s)=some (emit skip (scanned s) (Scratch.Map.external 2 1)):=by
    change (if scanned s 0 1 then if scanned s 0 0 then _ else _ else _)=_
    rw [v1,v0];rfl
  have out:=moved skip skip s _ op
  rw [show change s (Scratch.Map.external 2 1)=externalAt q text (l.length+1) j by
    dsimp only [s];rw [ex_move];simp [displacement]] at out
  exact out

theorem activate (l tail text:Word) (j:ℤ):
    let q:=l++true::tail
    travel (state q text l.length j skip) (state q text l.length j marker) 1:=by
  let q:=l++true::tail;let s:=externalAt q text l.length j
  have h:=raw_here l tail true
  have v0:scanned s 0 0=true:=h.1
  have v1:scanned s 0 1=true:=h.2
  have op:command skip Fin.elim0 (scanned s)=some (emit marker (scanned s) (Scratch.Map.external 1 1)):=by
    change (if scanned s 0 1 then if scanned s 0 0 then _ else _ else _)=_
    rw [v1,v0];rfl
  have out:=moved skip marker s _ op
  rw [show change s (Scratch.Map.external 1 1)=externalAt q text l.length j by
    dsimp only [s];rw [ex_move];simp [displacement]] at out
  exact out

theorem marker_true (l tail text:Word) (j:ℤ):
    let q:=l++true::tail
    travel (state q text l.length j marker) (state q text (l.length+1) j bit) 1:=by
  let q:=l++true::tail;let s:=externalAt q text l.length j
  have h:=raw_here l tail true
  have v0:scanned s 0 0=true:=h.1
  have v1:scanned s 0 1=true:=h.2
  have op:command marker Fin.elim0 (scanned s)=some (emit bit (scanned s) (Scratch.Map.external 2 1)):=by
    change (if scanned s 0 1 && scanned s 0 0 then _ else _)=_
    rw [v1,v0];rfl
  have out:=moved marker bit s _ op
  rw [show change s (Scratch.Map.external 2 1)=externalAt q text (l.length+1) j by
    dsimp only [s];rw [ex_move];simp [displacement]] at out
  exact out

theorem copy_bit (l tail text:Word) (b:Bool):
    let q:=l++b::tail
    travel (state q text l.length text.length bit)
      (state q (text++[b]) (l.length+1) ((text++[b]).length) marker) 1:=by
  let q:=l++b::tail;let s:=files q text l.length
  have h:=raw_here l tail b
  have v0:scanned s 0 0=b:=h.1
  have v1:scanned s 0 1=true:=h.2
  have op:command bit Fin.elim0 (scanned s)=some (emit marker (scanned s) (Scratch.Map.external 2 2 (some b))):=by
    change (if scanned s 0 1 then _ else _)=_
    rw [v1,v0];rfl
  have out:=moved bit marker s _ op
  rw [show change s (Scratch.Map.external 2 2 (some b))=files q (text++[b]) (l.length+1) by
    dsimp only [s];rw [ex_write];simp [displacement]] at out
  exact out

theorem marker_end (l tail text:Word):
    let q:=l++false::tail
    travel (state q text l.length text.length marker)
      (state q text l.length ((text.length:ℤ)-1) back) 1:=by
  let q:=l++false::tail;let s:=files q text l.length
  have v0:scanned s 0 0=false:=(raw_here l tail false).1
  have op:command marker Fin.elim0 (scanned s)=some (emit back (scanned s) (Scratch.Map.external 1 0)):=by
    change (if scanned s 0 1 && scanned s 0 0 then _ else _)=_
    rw [v0,Bool.and_false];rfl
  have out:=moved marker back s _ op
  rw [show change s (Scratch.Map.external 1 0)=externalAt q text l.length ((text.length:ℤ)-1) by
    dsimp only [s,files];rw [ex_move];simp [displacement,sub_eq_add_neg]] at out
  exact out

end Paper7.CircuitRace.FirstRecord
#print axioms Paper7.CircuitRace.FirstRecord.copy_bit
#print axioms Paper7.CircuitRace.FirstRecord.marker_end
