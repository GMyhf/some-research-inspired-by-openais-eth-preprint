import Paper7.CircuitLanguageCountSourceCells
import Paper7.NativeQueryBinarySource

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Source
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter NativeBoolean
open NativeArithmeticFile.Transpose (alphabet)

inductive Glyph where | fixed (s : Symbol) | data
def Glyph.symbol : Glyph→Bool→Symbol | .fixed s,_=>s | .data,b=>.literal b
def Glyph.src : Glyph→ℕ→ℕ | .fixed _,_=>0 | .data,i=>i
def Glyph.port (g : Glyph) (i : Term k):Term k:=match g with | .fixed _=>.constant 0 | .data=>i
theorem Glyph.port_val (g : Glyph) (i : Term k) (v : Fin k→ℕ):(g.port i).eval v=g.src (i.eval v):=by cases g <;>rfl
def glyphBit (g : Glyph) (h : Fin 7) (b : Bool):Bool:=alphabet.put (some (g.symbol b)) h
def piece (g : Glyph) (i : ℕ) (h : Fin 7):Cell:=⟨g.src i,glyphBit g h⟩
def packet (g : Glyph) (i : ℕ):=(List.finRange 7).map (piece g i)
def cells (g : Glyph) (N : ℕ):=(List.range N).flatMap (packet g)
theorem packet_len (g : Glyph) (i : ℕ):(packet g i).length=7:=by simp [packet]
theorem cell_len (g : Glyph) (N : ℕ):(cells g N).length=7*N:=by
  induction N with
  | zero=>rfl
  | succ n ih=>simp only [cells,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,packet_len] at *;omega

def lanes (g : Glyph) (i d : Term k):List (Fin 7)→Family k
  | []=>.empty
  | h::hs=>.seq (gateTemplate (g.port i) (g.port i) d (fun b _=>glyphBit g h b)) (lanes g i (d.plus (.constant 1)) hs)
theorem lanes_rows (g : Glyph) (i d : Term k) (hs : List (Fin 7)) (v : Fin k→ℕ):
    (lanes g i d hs).rows v=install (d.eval v) (hs.map (piece g (i.eval v))):=by
  induction hs generalizing d with
  | nil=>rfl
  | cons h hs ih=>
    simp only [lanes,Family.rows,gateTemplate,List.singleton_append,ih,Glyph.port_val,List.map_cons,install]
    rfl
def span (g : Glyph) (N d : Term k):Family k:=
  let i:Term (k+1):=.var (Fin.last k)
  .each N (lanes g i (d.up.plus ((Term.constant 7).times i)) (List.finRange 7))
theorem blocks (g : Glyph) (N d : ℕ):(List.range N).flatMap (fun i=>install (d+7*i) (packet g i))=install d (cells g N):=by
  induction N with
  | zero=>rfl
  | succ n ih=>
    simp only [cells,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [ih,install_append,show ((List.range n).flatMap (packet g)).length=7*n from cell_len g n]
    rfl
theorem span_rows (g : Glyph) (N d : Term k) (v : Fin k→ℕ):(span g N d).rows v=install (d.eval v) (cells g (N.eval v)):=by
  simp only [span,Family.rows,lanes_rows,Term.plus,Term.eval,Bin.eval,Term.lifted,Term.times_value,extend,Fin.lastCases_last]
  exact blocks g _ _

def size : List (Term k×Glyph)→Term k
  | []=>.constant 0
  | h::hs=>((Term.constant 7).times h.1).plus (size hs)
def allCells (v : Fin k→ℕ) (rs : List (Term k×Glyph)):=rs.flatMap (fun r=>cells r.2 (r.1.eval v))
def render (d : Term k):List (Term k×Glyph)→Family k
  | []=>.empty
  | h::hs=>.seq (span h.2 h.1 d) (render (d.plus ((Term.constant 7).times h.1)) hs)
theorem size_val (v : Fin k→ℕ) (rs : List (Term k×Glyph)):(size rs).eval v=(allCells v rs).length:=by
  induction rs with
  | nil=>rfl
  | cons h hs ih=>simp only [size,Term.plus,Term.eval,Bin.eval,Term.times_value,ih,allCells,List.flatMap_cons,List.length_append,cell_len]
theorem render_rows (d : Term k) (v : Fin k→ℕ) (rs : List (Term k×Glyph)):(render d rs).rows v=install (d.eval v) (allCells v rs):=by
  induction rs generalizing d with
  | nil=>rfl
  | cons h hs ih=>simp only [render,Family.rows,span_rows,ih,allCells,List.flatMap_cons,install_append,Term.plus,Term.eval,Bin.eval,Term.times_value,cell_len]
end Paper7.CircuitLanguages.Preparation.CountCompiler.Source
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Source.render_rows

