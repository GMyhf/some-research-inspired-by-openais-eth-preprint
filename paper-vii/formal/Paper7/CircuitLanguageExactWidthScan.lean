import Paper7.CircuitLanguageExactWidthGlyphs
import Paper7.CircuitOracleCompactMarkLoop

/-! Each source bit selects all seven bits of its literal symbol before
the physical source head advances. Occupancy, including a zero digit,
controls the loop termination at the right edge. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open Relativized Relativized.Counter Control WordSimulation.MultiTape NativeBoolean

def forward_ (_ : Snap 13):Micro 13:=⟨.right,fun _=>.stay,none⟩
def literalStep:Piece 13:=(choose (fun s=>s.value) (.write (bytes (.literal true))) (.write (bytes (.literal false)))).thenDo (.ofCode (single forward_))
def rawPart:=loopPiece (fun s=>s.present) literalStep
def data_ (l o : Word) (r : Fin 13→ℕ):Data 13:=⟨l.length,r,o⟩
def glyphs (x : Word):Word:=x.flatMap (fun b=>bytes (.literal b))

theorem first_glyph (l tail out : Word) (b : Bool) (r : Fin 13→ℕ) (A : Word→Bool):let x:=Fields.word (l++b::tail)
    Runs literalStep x A (data_ l out r) (data_ (l++[b]) (out++bytes (.literal b)) r) 11:=by
  let x:=Fields.word (l++b::tail)
  let d:=data_ l out r
  let h:=data_ l (out++bytes (.literal b)) r
  have val_:guardAt (fun s=>s.value) x d=b:=(Tagged.at_first l tail b).1
  have printed:Runs (choose (fun s=>s.value) (.write (bytes (.literal true))) (.write (bytes (.literal false)))) x A d h 9:=by
    cases b with
    | false=>apply chosen_no (n:=8) _ _ _ _ _ _ _ val_;simpa only [bytes_length] using run_write (bytes (.literal false)) x A d
    | true=>apply chosen_yes (n:=8) _ _ _ _ _ _ _ val_;simpa only [bytes_length] using run_write (bytes (.literal true)) x A d
  have go:=actual forward_ x A h
  have eq:effect (forward_ (snapshot x (h.atPC (0:Fin 2)))) h=data_ (l++[b]) (out++bytes (.literal b)) r:=by
    simp [effect,forward_,data_,h,Move.int,Move.code,displacement,Move.nat]
  rw [eq] at go
  exact run_join printed go

theorem scanned (l xs out : Word) (r : Fin 13→ℕ) (A : Word→Bool):let x:=Fields.word (l++xs)
    Runs rawPart x A (data_ l out r) (data_ (l++xs) (out++glyphs xs) r) (13*xs.length):=by
  induction xs generalizing l out with
  | nil=>
    simp only [List.append_nil,glyphs,List.flatMap_nil,List.length_nil,Nat.mul_zero]
    apply MarkScan.finish
    exact after_cell (Fields.word l)
  | cons b xs ih=>
    let v:=bytes (.literal b)
    have one:=first_glyph l xs out b r A
    have more:=ih (l++[b]) (out++v)
    simp only [List.append_assoc,List.singleton_append] at more
    have isLive:guardAt (fun s=>s.present) (Fields.word (l++b::xs)) (data_ l out r)=true:=(Tagged.at_first ..).2
    have path:=MarkScan.again isLive one more
    simpa only [rawPart,glyphs,List.flatMap_cons,List.append_assoc,List.length_cons,Nat.mul_succ,Nat.add_comm (13*xs.length) 13,v] using path

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.scanned
