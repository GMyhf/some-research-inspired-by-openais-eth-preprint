import Paper7.NativeValueProbeRowInput
import Paper7.WordClassAdvice

/-! An ordered list of real source wire names is supplied as framed
unary pointers. The ordinary machine reads every requested port spin
from the guessed whole assignment. The same routine serves nonlocal
layouts, empty local scopes, and repeated names. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive.History
open NormalBarrier.QuotientRecovery WordClass.Physical CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
structure Ports where
  n:ℕ
  k:ℕ
  ids:Fin k→Fin n
  spin:Fin n→Bool
namespace Ports
def names (z:Ports):=List.ofFn (fun i=>tally (z.ids i).val)
def directory (z:Ports):=FoldFiles.frames z.names
def source (z:Ports):=pair z.directory (List.ofFn z.spin)
def answer (z:Ports):=List.ofFn (fun i=>z.spin (z.ids i))
abbrev One:=Σz:Ports,Fin z.k
def ix (s:One):Fin s.1.names.length:=⟨s.2.val,by simpa only [names,List.length_ofFn] using s.2.isLt⟩
theorem total:Num source Ports.k:=((frame_count (xs:=names) (copy source).first)).congr (fun z=>by simp [names])
theorem index:Num (indexed source Ports.k) (fun a=>(a.1.ids a.2).val):=by
  let p:=copy (indexed source Ports.k)
  exact (item p.first.first ix p.second).congr (fun a=>by simp only [ix,names,Fin.getElem_fin,List.getElem_ofFn])
theorem read:Prints source answer:=by
  apply vector source Ports.k (fun z i=>z.spin (z.ids i)) total
  exact ProbeRow.bitAt (indexed source Ports.k) (fun s=>s.1.n) (fun s=>s.1.spin) (fun s=>s.1.ids s.2)
    (copy _).first.second index
theorem cost (z:Ports):z.source.length≤2*(z.k*(2*z.n+1))+z.n+1:=by
  have count:z.directory.length≤z.k*(2*z.n+1):=by
    apply (WordClass.Advice.frames_small z.names z.n ?_).trans_eq
    · simp [names]
    · intro s hs;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hs;simp only [tally,List.length_replicate];exact (z.ids j).isLt.le
  change (pair z.directory (List.ofFn z.spin)).length≤_
  rw [NativeDfsLeaf.Product.pair_size,List.length_ofFn];omega
end Ports
end Paper7.OrdinaryMenuProbe
#print axioms Paper7.OrdinaryMenuProbe.Ports.read
#print axioms Paper7.OrdinaryMenuProbe.Ports.cost
