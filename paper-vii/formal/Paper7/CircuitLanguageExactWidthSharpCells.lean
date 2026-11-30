import Paper7.CircuitLanguageExactWidthEnumerateInputs
import Paper7.CircuitLanguageScratchFiles
import Paper7.CircuitLanguagePhysicalOrigin

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape ReductionLanguages

abbrev Glyph:=Fin 2→Bool
def occupied (b : Bool):Glyph:=fun j=>if j=0 then b else true
def blank:Glyph:=fun _=>false
def wordCell (xs : Word) (z : ℤ):Glyph:=if z<0 then blank else (xs[z.toNat]?).elim blank occupied

theorem canonical (xs : Word) (z : ℤ) (j : Fin 2):wordCell xs z j=RawWriter.sourceCell (Fields.word xs) z j:=by
  by_cases neg:z<0
  · rw [wordCell,if_pos neg,RawWriter.sourceCell,if_pos neg];rfl
  · rw [wordCell,if_neg neg,RawWriter.sourceCell,if_neg neg]
    dsimp only [Fields.word]
    by_cases live:z.toNat<xs.length
    · rw [List.getElem?_eq_getElem live,dif_pos live]
      fin_cases j <;>rfl
    · rw [List.getElem?_eq_none (by omega),dif_neg live];rfl

theorem inside_cell (xs : Word) (n : ℕ) (small:n<xs.length):
    wordCell xs (n:ℤ)=occupied xs[n]:=by rw [wordCell,if_neg (Int.natCast_nonneg _).not_gt,Int.toNat_natCast,List.getElem?_eq_getElem small];rfl
theorem cell_here (l r : Word) (b : Bool):wordCell (l++b::r) (l.length:ℤ)=occupied b:=by
  rw [wordCell,if_neg (Int.natCast_nonneg _).not_gt,Int.toNat_natCast,List.getElem?_append_right (by omega),Nat.sub_self];rfl
theorem cell_end (xs : Word):wordCell xs (xs.length:ℤ)=blank:=by
  rw [wordCell,if_neg (Int.natCast_nonneg _).not_gt,Int.toNat_natCast,List.getElem?_eq_none (by omega)];rfl
theorem before_cell (xs : Word):wordCell xs (-1)=blank:=rfl

def alter (xs : Word) (z : ℤ) (b : Option Bool) (p : ℤ):Glyph:=
  if p=z then b.elim (wordCell xs p) occupied else wordCell xs p
theorem keep (xs : Word) (z : ℤ):alter xs z none=wordCell xs:=by funext p;unfold alter;split <;>rfl
theorem append_cell (xs : Word) (b : Bool):alter xs (xs.length:ℤ) (some b)=wordCell (xs++[b]):=by
  funext p
  by_cases eq:p=(xs.length:ℤ)
  · subst p;simp only [alter,if_true,Option.elim_some,cell_here]
  · rw [alter,if_neg eq]
    by_cases neg:p<0
    · simp only [wordCell,neg,if_true]
    · have pos:0≤p:=by omega
      rw [wordCell,wordCell,if_neg neg,if_neg neg]
      by_cases lt:p.toNat<xs.length
      · rw [List.getElem?_append_left lt]
      · have beyond:xs.length<p.toNat:=by omega
        rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp;omega)]

theorem replace_cell (l r : Word) (a b : Bool):alter (l++a::r) (l.length:ℤ) (some b)=wordCell (l++b::r):=by
  funext p
  by_cases eq:p=(l.length:ℤ)
  · subst p;simp only [alter,if_true,Option.elim_some,cell_here]
  · rw [alter,if_neg eq]
    by_cases neg:p<0
    · simp only [wordCell,neg,if_true]
    · rw [wordCell,wordCell,if_neg neg,if_neg neg]
      by_cases lt:p.toNat<l.length
      · rw [List.getElem?_append_left lt,List.getElem?_append_left lt]
      · have pp:0≤p:=by omega
        have nd:0<p.toNat-l.length:=by omega
        rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
        generalize eh:p.toNat-l.length=n at nd ⊢
        cases n with | zero=>omega | succ n=>rfl

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.replace_cell

