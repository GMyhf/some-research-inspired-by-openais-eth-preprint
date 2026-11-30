import Paper7.CircuitRaceController
import Paper7.NativeDfsFiniteDispatch

/-! A fixed collection of ordinary algorithms may be raced on an arbitrary
run-time list of tagged original inputs. Tags are physically consumed; neither
the winner nor any running time is supplied. All advertised bounds compare
against the actual complete run of each selected algorithm. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Entry (m:ℕ) where
  method:Fin m
  input:Word

def Entry.file (x:Entry m):Word:=Fields.unary x.method.val++x.input

structure Menu (alg:Fin m→Routine) where
  items:List (Entry m)
  nonempty:items≠[]
  answer:Word
  workspace:ℕ
  valid:∀x∈items,∃t,(alg x.method).takes x.input answer t workspace

def Menu.files {alg:Fin m→Routine} (p:Menu alg):List Word:=p.items.map Entry.file
def Menu.source {alg:Fin m→Routine} (p:Menu alg):Word:=Scratch.Map.media id p.files

theorem Menu.input_size {alg:Fin m→Routine} (p:Menu alg) (x:Entry m) (hx:x∈p.items):
    x.input.length≤p.source.length:=by
  have one:= (MapFiles.media_inputs (id:Word→Word) p.files).2 x.file (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have tagged:x.input.length≤x.file.length:=by
    unfold Entry.file;rw [List.length_append];omega
  exact tagged.trans one

theorem algorithms (default_:Routine) (alg:Fin m→Routine):
    ∃R:Decider,∃r:Fin R.k,∃A e:ℕ,∀p:Menu alg,
      let P:=A*(p.source.length+p.workspace+1)^e
      ∃u,FileCall.Returns R r (Fields.word p.source) (Fields.word p.answer) u P ∧
        ∀x∈p.items,∀t,(alg x.method).takes x.input p.answer t p.workspace→u≤P*(t+1):=by
  obtain ⟨Z,H,h,dispatch⟩:=Routines.tagged default_ alg
  obtain ⟨R,r,B,b,race⟩:=ordinary Z.device Z.out
  let tagFee:=fun n=>H*(n+1)^h
  let raceFee:=fun n=>B*(n+tagFee n+1)^b
  have poly:PolyBound (fun n=>raceFee n*(tagFee n+1)+raceFee n):=by
    dsimp only [tagFee,raceFee]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly
  refine ⟨R,r,A,e,?_⟩
  intro p
  let U:=p.source.length+p.workspace
  let F:=tagFee U
  let Q:=raceFee U
  let P:=A*(U+1)^e
  have send (x:Entry m) (hx:x∈p.items) (t:ℕ)
      (ok:(alg x.method).takes x.input p.answer t p.workspace):
      ∃v≤F+t,Z.takes x.file p.answer v (F+p.workspace):=by
    obtain ⟨v,hv,done⟩:=dispatch x.method x.input p.answer t p.workspace ok
    have length_:x.input.length≤U:=(p.input_size x hx).trans (Nat.le_add_right ..)
    have overhead:H*(x.input.length+1)^h≤F:=Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right length_ 1) _)
    exact ⟨v,by omega,space_mono done (Nat.add_le_add_right overhead _)⟩
  let contest:Portfolio Z.device Z.out:={
    inputs:=p.files
    nonempty:=by
      intro empty
      have:=List.map_eq_nil_iff.mp empty
      exact p.nonempty this
    answer:=p.answer
    workspace:=F+p.workspace
    valid:=by
      intro xs member
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp member
      obtain ⟨t,done⟩:=p.valid x hx
      obtain ⟨v,_,ret⟩:=send x hx t done
      exact ⟨v,ret⟩ }
  obtain ⟨u,hu,returned⟩:=race contest
  have source:contest.source=p.source:=rfl
  have price:B*(contest.source.length+contest.workspace+1)^b=Q:=by
    change B*(p.source.length+(F+p.workspace)+1)^b=B*(p.source.length+p.workspace+F+1)^b
    congr 2;omega
  rw [price] at hu returned
  rw [source] at returned
  have total:Q*(F+1)+Q≤P:=pay U
  change FileCall.Returns R r (Fields.word p.source) (Fields.word p.answer) u Q at returned
  refine ⟨u,space_mono returned (show Q≤P by omega),?_⟩
  intro x hx t ok
  obtain ⟨v,hv,finished⟩:=send x hx t ok
  have earliest:=contest.le_halt x.file (List.mem_map.mpr ⟨x,hx,rfl⟩) v finished.1
  have growth:contest.fastest+1≤(F+1)*(t+1):=by nlinarith
  calc u≤Q*(contest.fastest+1):=hu
       _≤Q*((F+1)*(t+1)):=Nat.mul_le_mul_left Q growth
       _=(Q*(F+1))*(t+1):=(Nat.mul_assoc ..).symm
       _≤P*(t+1):=Nat.mul_le_mul_right _ (by omega)

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.algorithms
