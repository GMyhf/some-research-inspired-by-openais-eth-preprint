import Paper7.GlobalLayoutCatalog

/-! The original source tables of a fixed degree bounded ordinary network
supply all direct probe witnesses, including their true ring-coordinate
threshold. The classifier uses the single compiled native verifier. -/
noncomputable section
namespace Paper7.GlobalLayout.Threshold
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive NativeDfsActive.History
open NativeDfsLeaf NativeBinary PermissionCoordinateInput NativeDfsNetwork NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
open scoped Classical

def table (h:Direct.Problem) (i:Fin (h.g.V+h.g.H)) (s:Files.Word):Files.Word:=words h.g.p h.g.ell (h.entry i s)
def store (h:Direct.Problem) (d:ℕ):=Catalog.descriptor (table h) d
def install (h:Direct.Problem) (d:ℕ):Direct.Problem:=
  ⟨{h.g with descriptor:=store h d},h.entry⟩

theorem original_size (h:Direct.Problem) (d:ℕ):
    (store h d).length≤(h.g.V+h.g.H)*(2*((d+1)*(2*(2^d*(2*(h.g.ell*h.g.p)+1))+1))+1):=by
  apply Catalog.size_ _ _ _;intro i b _
  exact (PermissionCoordinateInput.bytes ..).le

theorem name_fit (h:Direct.Problem) (i:Fin (h.g.V+h.g.H)):i.val<2^h.g.width:=by
  have low:h.g.V+h.g.H≤h.g.width:=by unfold OriginalGraph.width Directory.Creation.originWidth Directory.charge;omega
  exact i.isLt.trans_le (low.trans (Nat.lt_two_pow_self.le))

def native (v:Read) (raw:v.site=.original) (d:ℕ) (small:v.bs.length≤d):Catalog.Job where
  pop:=v.h.g.V+v.h.g.H
  depth:=d
  table:=table v.h
  vertex:=v.rootID raw
  w:=v.h.g.width
  fit:=name_fit v.h _
  bits:=v.bs
  degree:=small

theorem source_tables {α:Type} (reads:α→Read) (depth:α→ℕ)
    (tables:∀a,(reads a).h.g.descriptor=store (reads a).h (depth a))
    (degree:∀a,(reads a).site=.original→(reads a).bs.length≤depth a):
    Archived.OriginalComputes reads:=by
  let j:=fun a:Archived.Root reads=>native (reads a.val) a.property (depth a.val) (degree a.val a.property)
  have ready (a:Archived.Root reads):(Archived.rootJob reads a).metadata.request=Catalog.file (j a):=by
    change pair (reads a.val).h.g.descriptor _=pair (store (reads a.val).h (depth a.val)) _
    rw [tables];rfl
  apply ((Catalog.read_.computes.reindex j).source_congr (fun a=>(ready a).symm)).congr
  intro a;rfl

theorem ordinary {α:Type} (asked:α→ModeSample.At) (depth:ProbeOwners.Vertex (ProbeDirect.draw asked)→ℕ)
    (tables:∀a,(ProbeOwners.read_ (ProbeDirect.draw asked) a).h.g.descriptor=store
      (ProbeOwners.read_ (ProbeDirect.draw asked) a).h (depth a))
    (degree:∀a,(ProbeOwners.read_ (ProbeDirect.draw asked) a).site=.original→
      (ProbeOwners.read_ (ProbeDirect.draw asked) a).bs.length≤depth a)
    (collapse:CountsInFP):Prints (ModeSample.file asked) (ModeSample.value asked):=
  ProbeDirect.ordinary asked collapse (source_tables _ depth tables degree)
end Paper7.GlobalLayout.Threshold
#print axioms Paper7.GlobalLayout.Threshold.source_tables
#print axioms Paper7.GlobalLayout.Threshold.ordinary
