import Paper7.NativeValueFactorProduct
import Paper7.WordClassPhysicalLists
import Paper7.OrdinaryMenuCounting

/-! An ordinary variable-size product of native factors. The public source
contains the local descriptions, not their values at the guessed spins.
Every record is selected from the stored directory and interpreted before
multiplication. The empty packet product is covered. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe
open NormalBarrier.QuotientRecovery
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original NativeValueOracle WordClass.Physical CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators
attribute [local irreducible] Prints Computes
variable {α:Type} (s w ell n:α→ℕ)
structure Batch where
  count:α→ℕ
  spec:(a:α)→Fin (count a)→Files.Word
  value:(a:α)→Fin (count a)→(Fin (n a)→Bool)→Element (s a) (w a) (ell a)
namespace Batch
variable {s w ell n} (B:Batch s w ell n)
def records (a:α):=List.ofFn (B.spec a)
def dims (a:α):Fin 3→ℕ:=![s a,w a,ell a]
def source (a:α):=pair (tuple (dims (s:=s) (w:=w) (ell:=ell) a)) (FoldFiles.frames (B.records a))
abbrev Draw (n:α→ℕ):=Σa,Fin (n a)→Bool
abbrev Index:=Σv:Draw n,Fin (B.count v.1)
def raw (v:Draw n):=pair (B.source v.1) (List.ofFn v.2)
def request (v:B.Index):=pair (B.raw v.1) (tally v.2.val)
def call (v:B.Index):=pair (B.spec v.1.1 v.2) (List.ofFn v.1.2)
def row (v:B.Index):=block (s v.1.1) (w v.1.1) (ell v.1.1) (B.value v.1.1 v.2 v.1.2)
def bank (v:Draw n):Factors.Bank:=⟨s v.1,w v.1,ell v.1,B.count v.1,fun j=>B.value v.1 j v.2⟩
theorem count_:Num (B.raw) (fun v=>B.count v.1):=
  (frame_count (xs:=fun v:Draw n=>B.records v.1) (copy B.raw).first.second).congr (fun v=>by simp [records])
def slot (v:B.Index):Fin (B.records v.1.1).length:=⟨v.2.val,by simpa only [records,List.length_ofFn] using v.2.isLt⟩
theorem fetch:Prints (B.request) (B.call):=by
  let p:=copy B.request
  have d:=item (xs:=fun v:B.Index=>B.records v.1.1) p.first.first.second B.slot p.second
  exact (d.congr (fun v=>by simp only [records,slot,Fin.getElem_fin,List.getElem_ofFn])).both p.first.second
theorem shape:Prints B.raw (fun v=>(B.bank v).shape.source):=by
  let p:=(copy B.raw).first.first
  let field:=fun (j:Fin 3)=>p.then_ ((tuple_field (dims (s:=s) (w:=w) (ell:=ell)) j).reindex (fun v:Draw n=>v.1))
  exact (constant B.raw []).both ((field 0).both ((field 1).both ((field 2).both (B.count_.both (constant B.raw [])))))
theorem product (one:Prints B.call B.row):Prints B.raw (fun v=>(B.bank v).answer):=by
  have entries:Prints B.raw (fun v=>(B.bank v).data):=
    ChoiceGrid.collect B.raw (fun v=>B.count v.1) (fun v j=>B.row ⟨v,j⟩) B.count_ (B.fetch.then_ one)
  exact (B.shape.both entries).then_ (Capped.totalize (Factors.product_file.reindex B.bank))
end Batch
end Paper7.OrdinaryMenuProbe
#print axioms Paper7.OrdinaryMenuProbe.Batch.product
