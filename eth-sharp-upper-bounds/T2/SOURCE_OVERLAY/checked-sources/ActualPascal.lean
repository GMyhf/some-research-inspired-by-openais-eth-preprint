import PascalFrame
import TrackBinomial
import TrackGather

/-! Uniform generation of the exact Pascal archive used by native unrank.
Two actual measured gather loops compute, stamp and concatenate every cell;
no table appears in the producer's input. -/
noncomputable section
namespace SharpETH.Compact.ActualPascal
open Paper7 NativeDfsControl.Files NativeBinary
open SharpETH.Compact.ActualTrack
open NativeDfsNetwork.Directory.Creation.Assemble
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

abbrev Site := (Nat×Nat)×Nat
def Site.src (s : Site) := pair (pair (tally s.1.1) (tally s.1.2)) (tally s.2)
def Site.n (s : Site) := s.1.1
def Site.a (s : Site) := s.1.2
def Site.c (s : Site) := s.2

def cell (N a c : Nat) :=
  NativeDfsControl.Archive.stamp (List.ofFn (PascalFrame.key N (min N a) (min N c)))
    (encode (N+1) (PascalFrame.digit N a c))

theorem diff {A : Type} {src : A→List Bool} {x y : A→Nat}
    (X : Prints src (fun s=>tally (x s))) (Y : Prints src (fun s=>tally (y s))) :
    Prints src (fun s=>tally (x s-y s)) := by
  let v : A→Fin 2→Nat := fun s=>![x s,y s]
  have all_ (i : Fin 2) : Prints src (fun s=>tally (v s i)) := by
    fin_cases i
    · exact X
    · exact Y
  exact term src (by decide:2≤252) v all_ ((Term.var 0).minus (.var 1))

theorem smaller {A : Type} {src : A→List Bool} {n a : A→Nat}
    (N : Prints src (fun s=>tally (n s))) (S : Prints src (fun s=>tally (a s))) :
    Prints src (fun s=>tally (min (n s) (a s))) := by
  apply (diff S (diff S N)).congr
  intro s
  congr 1
  by_cases h : n s≤a s
  · rw [min_eq_left h]; omega
  · rw [min_eq_right (by omega)]; omega

theorem operand : Prints Site.src (fun s=>encode (s.n+1) (PascalFrame.digit s.n s.a s.c)) := by
  let src := copy Site.src
  have p : Prints Site.src (fun s : Site=>tally (s.n+1)) := src.first.first.successor
  have a : Prints Site.src (fun s=>tally s.a) := src.first.second
  have c : Prints Site.src (fun s=>tally s.c) := src.second
  let b : Site→BinomJob := fun s=>⟨s.n+1,s.c,s.a-s.c⟩
  have raw : Prints Site.src (fun s => (b s).src) := p.both (c.both (diff a c))
  have fact := raw.then_ (prints_binom.reindex b)
  have zero : Prints Site.src (fun s=>encode (s.n+1) (0 : FinitePrecision.Word (s.n+1))) := by
    apply (p.then_ (substitute (fun s : Site=>tally (s.n+1)) (fun _=>[false]))).congr
    intro s
    rw [←List.map_eq_flatMap,List.map_const',tally,List.length_replicate,
      show (0 : FinitePrecision.Word (s.n+1))=(0 : Nat) by simp,encode_cast,low_zero]
  apply ((diff c a).ifEmpty fact zero).congr
  intro s
  change (if (tally (s.c-s.a)).length=0 then
     encode (s.n+1) (((s.c+(s.a-s.c)).choose s.c : Nat) : FinitePrecision.Word (s.n+1))
    else _) = _
  by_cases h : s.c≤s.a
  · have e : s.c+(s.a-s.c)=s.a := by omega
    have k : s.c-s.a=0 := by omega
    simp [k,e,tally,PascalFrame.digit]
  · have k : s.c-s.a≠0 := by omega
    have z : s.a.choose s.c=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [k,z,tally,PascalFrame.digit]

theorem one_cell : Prints Site.src (fun s => cell s.n s.a s.c) := by
  let src := copy Site.src
  have p : Prints Site.src (fun s : Site=>tally (s.n+1)) := src.first.first.successor
  have n : Prints Site.src (fun s : Site=>tally s.n) := src.first.first
  have a : Prints Site.src (fun s : Site=>tally s.a) := src.first.second
  have c : Prints Site.src (fun s : Site=>tally s.c) := src.second
  let full := fun s : Site => List.ofFn (PascalFrame.key s.n (min s.n s.a) (min s.n s.c))
  have printed : Prints Site.src full :=
    ((PascalFrame.cut p (smaller n a) (fun _=>min_le_left ..)).append
      (PascalFrame.cut p (smaller n c) (fun _=>min_le_left ..))).congr
      (fun s=>(PascalFrame.key_word s.n _ _).symm)
  exact (printed.both operand).then_
    (NativeDfsControl.Archive.annotated full (fun s=>encode (s.n+1) (PascalFrame.digit s.n s.a s.c)))

def row (N a : Nat) := (List.range (N+1)).flatMap (cell N a)

theorem one_row : Computes (fun s : Nat×Nat=>pair (tally s.1) (tally s.2)) (fun s=>row s.1 s.2) := by
  let n := Prod.fst (α:=Nat) (β:=Nat)
  let w := fun s : Nat×Nat=>pair (tally s.1) (tally s.2)
  let src := copy w
  let one := gather w n (fun s c=>cell s.1 s.2 c) one_cell.computes
  exact (src.first.both src).computes.then_ one

theorem entire : Computes tally (fun N=> (List.range (N+1)).flatMap (row N)) := by
  let run := gather tally id row one_row
  exact ((copy tally).both (copy tally)).computes.then_ run

theorem identity (N : Nat) :
    (List.range (N+1)).flatMap (row N) = PascalFrame.bank N := by
  unfold row PascalFrame.bank PascalFrame.frames PascalFrame.menu NativeDfsControl.Archive.book
  simp only [SProd.sprod,List.product,List.map_flatMap,List.map_map,List.flatMap_assoc,
    List.flatMap_map]
  apply List.flatMap_congr
  intro a ha
  have aN := Nat.le_of_lt_succ (List.mem_range.mp ha)
  apply List.flatMap_congr
  intro c hc
  have cN := Nat.le_of_lt_succ (List.mem_range.mp hc)
  simp [cell,min_eq_right aN,min_eq_right cN]

theorem produces : Computes tally PascalFrame.bank := entire.congr identity

#print axioms operand
#print axioms one_cell
#print axioms one_row
#print axioms entire
#print axioms identity
#print axioms produces
end SharpETH.Compact.ActualPascal
