import Paper7.OrdinaryMenuProbePorts
import Paper7.GlobalLayoutCatalog

/-! A source table is a bank of integral local tensor entries, encoded at the
requested precision. Its port pointers select the actual X or Y assignment
bits. A single deterministic machine reads the indexed native word. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe
open NormalBarrier.QuotientRecovery
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.History NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original NativeValueOracle WordClass.Physical CircuitLanguages
open CircuitLanguages.Preparation ReductionLanguages GlobalLayout.Catalog
attribute [local irreducible] Prints
structure Vertex where
  s:ℕ
  w:ℕ
  ell:ℕ
  n:ℕ
  k:ℕ
  ids:Fin k→Fin n
  table:(Fin k→Bool)→Element s w ell
namespace Vertex
def value (z:Vertex) (x:Files.Word):Files.Word:=
  block z.s z.w z.ell (z.table (fun i=>x[i.val]?.getD false))
def rows (z:Vertex):=bank z.value z.k
def directory (z:Vertex):=FoldFiles.frames (z.rows)
def names (z:Vertex):=FoldFiles.frames (List.ofFn (fun i=>tally (z.ids i).val))
def spec (z:Vertex):=pair z.directory z.names
abbrev Draw:=Σz:Vertex,Fin z.n→Bool
def Draw.source (v:Draw):=pair v.1.spec (List.ofFn v.2)
def Draw.ports (v:Draw):Ports:=⟨v.1.n,v.1.k,v.1.ids,v.2⟩
def Draw.bits (v:Draw):=v.ports.answer
def Draw.address (v:Draw):Fin v.1.rows.length:=⟨BinaryIndex.value v.bits,by
  change _<(List.ofFn (fun i:Fin (2^v.1.k)=>_)).length
  rw [List.length_ofFn]
  simpa only [Draw.bits,Ports.answer,List.length_ofFn] using FiniteThreshold.number_lt v.bits.get⟩
theorem local_word (v:Draw):v.1.value v.bits=block v.1.s v.1.w v.1.ell (v.1.table (v.2∘v.1.ids)):=by
  apply congrArg (block _ _ _);apply congrArg v.1.table;funext i
  simp [Draw.bits,Ports.answer,Draw.ports]
theorem actual:Prints Draw.source (fun v=>block v.1.s v.1.w v.1.ell (v.1.table (v.2∘v.1.ids))):=by
  let p:=copy Draw.source
  have b:Prints Draw.source Draw.bits:=(p.first.second.both p.second).then_ (Ports.read.reindex Draw.ports)
  have cap:=frame_count (xs:=fun v:Draw=>v.1.rows) p.first.first
  have number:=CNFPad.bounded_number Draw.source Draw.bits _ b cap (fun v=>v.address.isLt.le)
  apply (item p.first.first Draw.address number).congr;intro v
  have len:v.bits.length=v.1.k:=by simp [Draw.bits,Ports.answer,Draw.ports]
  have address_:CircuitEncoding.Code.field v.1.k (BinaryIndex.value v.bits)=v.bits:=len ▸ BinaryIndex.own v.bits
  simpa only [rows,bank,Draw.address,Fin.getElem_fin,List.getElem_ofFn,address_] using local_word v
theorem book_size (z:Vertex):z.directory.length≤2^z.k*(2*(z.ell*PermissionModulusSchedule.degree z.s*z.w)+1):=by
  apply (WordClass.Advice.frames_small z.rows _ ?_).trans_eq
  · rw [rows,bank,List.length_ofFn]
  · intro v hv;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv;exact (width ..).le
end Vertex
end Paper7.OrdinaryMenuProbe
#print axioms Paper7.OrdinaryMenuProbe.Vertex.actual
#print axioms Paper7.OrdinaryMenuProbe.Vertex.book_size
