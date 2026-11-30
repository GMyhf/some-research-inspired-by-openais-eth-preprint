import ClauseSingleton
import NativeIncidenceQuery

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpETH.Compact
open NativeHighTerm (mask)
open NativeIncidenceEnvelope (Join actual_union)
open NativeSupportNormalize (records records_cons)
open SharpUpper.Canonical.Loop (Computes.selectEmpty)

theorem singleton_mask (s : Site) : s.singleton = mask ({s.v}:Finset (Fin s.n)) := by
  apply List.ext_getElem
  · simp [singleton_width,mask]
  · intro i h _
    have e : i<s.n := by simpa only [singleton_width] using h
    have q := singleton_bit s i h
    simp only [mask,List.getElem_ofFn,Finset.mem_singleton]
    rw [q]
    congr 1
    exact propext ⟨fun eq=>Fin.ext eq,fun eq=>congrArg Fin.val eq⟩

structure TermStep where
  pos : Site
  positive : Bool
  prior : Finset (Fin pos.n)

def TermStep.input (s : TermStep) := pair s.pos.input (pair [s.positive] (mask s.prior))
def TermStep.join (s : TermStep) : Join := ⟨s.pos.n,s.prior,{s.pos.v}⟩
def TermStep.terms (s : TermStep) : List (Finset (Fin s.pos.n)) :=
  if s.positive then [s.prior,s.prior∪{s.pos.v}] else [s.prior∪{s.pos.v}]
def TermStep.out (s : TermStep) := records s.terms

private theorem same_pair (a b : List Bool) : pair a b=SharpUpper.Canonical.pair a b := rfl

theorem actual_literal_term : Computes TermStep.input TermStep.out := by
  let src := TermStep.input
  have raw := copy src
  have keep := raw.second.second
  have sing := (raw.first.then_ (singleton_prints.reindex TermStep.pos)).congr
    (fun s=>singleton_mask s.pos)
  have updated := (keep.both sing).computes.then_ (actual_union.reindex TermStep.join)
  have printable := updated.both (constant src []).computes
  have old := keep.both (constant src [])
  have both := old.computes.append printable
  have flag := (raw.second.first.then_ (substitute (fun s : TermStep=>[s.positive])
    (fun b=>if b then [] else [false]))).computes
  apply (SharpUpper.Canonical.Loop.Computes.selectEmpty flag both printable).congr
  intro s
  cases h:s.positive <;> simp [TermStep.terms,TermStep.out,TermStep.join,h,records,
    SharpUpper.Canonical.serial,same_pair]

#print axioms singleton_mask
#print axioms actual_literal_term
end SharpETH.GeneralSender.ClauseBank
