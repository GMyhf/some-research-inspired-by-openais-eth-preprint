import IsolatedProductGenerated
import NativePortFilter

/-! Generate a test's selected incidence row from the actual shared
mask and its static selector, leaving its original monomial row bank
unaltered. The test can use only its own incidence bits. -/
noncomputable section
namespace SharpETH.Compact.NativeTestProjection
open Paper7 NativeDfsControl.Files NativePhysicalSlots

structure Item (w : Nat) where
  flags : Fin w→Bool
  terms : List (Finset (Fin (slots flags).length))

structure Query where
  w : Nat
  data : Fin w→Bool
  item : Item w

def Query.sel (a : Query) := (slots a.item.flags).map a.data

def Query.support (a : Query) : Finset (Fin (slots a.item.flags).length) :=
  Finset.univ.filter (fun i => a.data ((slots a.item.flags)[i.val]'i.isLt))

def Query.job (a : Query) : IsolatedProduct.Item :=
  ⟨(slots a.item.flags).length,a.item.terms,a.support⟩

def Query.bank (a : Query) := (MonomialScan.query a.item.terms ∅).bank

def Query.src (a : Query) := pair (pair (List.ofFn a.item.flags) (List.ofFn a.data)) a.bank

theorem word (a : Query) :
    List.ofFn (MonomialScan.query a.item.terms a.support).key = a.sel := by
  apply List.ext_getElem
  · simp [Query.sel,MonomialScan.query]
  · intro i hi hj
    have hq : i<(slots a.item.flags).length := by simpa only [Query.sel,List.length_map] using hj
    unfold Query.sel
    rw [List.getElem_ofFn,List.getElem_map]
    simp only [MonomialScan.query, Query.support,Finset.mem_filter,Finset.mem_univ,true_and]
    cases a.data ((slots a.item.flags)[i]'hq) <;> rfl

theorem prints_job : Prints Query.src (fun a=>a.job.mono) := by
  let raw := copy Query.src
  have decode : Prints Query.src Query.sel :=
    raw.first.then_ (NativePortFilter.prints.reindex
      (fun x : Query=>NativePortFilter.Job.mk x.w x.item.flags x.data))
  apply (decode.both raw.second).congr
  intro a
  unfold IsolatedProduct.Item.mono Query.job NativeDfsControl.Archive.Query.file
  rw [word,MonomialScan.bank_independent_support a.item.terms a.support ∅]
  rfl

#print axioms word
#print axioms prints_job
end SharpETH.Compact.NativeTestProjection
