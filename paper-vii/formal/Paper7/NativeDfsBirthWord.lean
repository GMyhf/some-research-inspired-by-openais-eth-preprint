import Paper7.NativeDfsInheritedSpins
import Paper7.NativeDfsLeafMaskSum
/-! A later inherited vertex can present its own compact incident
word to the creation callback. Reconstruct arbitrary unmentioned
edge bits as zeros and preserve every supplied ordered port bit. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PortWords
open NativePhysicalSlots NativePhysicalSlots.File

def spread (x:Fin E→Fin V) (v:Fin V) (bits:List Bool) (e:Fin E):Bool:=
  let edges:=slots (incidents x v)
  bits[edges.idxOf e]?.getD false

theorem compressed_length (x:Fin E→Fin V) (v:Fin V) (σ:Fin E→Bool):
    (word x v σ).length=(slots (incidents x v)).length:=List.length_map _

theorem spread_word (x:Fin E→Fin V) (v:Fin V) (bits:List Bool)
    (fits:bits.length=(slots (incidents x v)).length):word x v (spread x v bits)=bits:=by
  let es:=slots (incidents x v)
  have nd:es.Nodup:=by
    exact (List.nodup_finRange E).filter _
  apply List.ext_getElem
  · exact (compressed_length ..).trans fits.symm
  · intro j h₁ h₂
    have je:j<es.length:=by rw [←fits];exact h₂
    have eq:es.idxOf es[j]=j:=List.idxOf_getElem nd j je
    change (es.map (spread x v bits))[j]=bits[j]
    rw [List.getElem_map]
    change bits[es.idxOf es[j]]?.getD false=bits[j]
    rw [eq,List.getElem?_eq_getElem h₂];rfl

theorem spread_at (x:Fin E→Fin V) (v:Fin V) (σ:Fin E→Bool) (e:Fin E) (hit:x e=v):
    spread x v (word x v σ) e=σ e:=by
  let es:=slots (incidents x v)
  have at_:e∈es:=by
    apply List.mem_filter.mpr;exact ⟨List.mem_finRange _,by simp [incidents,hit]⟩
  have j:es.idxOf e<es.length:=List.idxOf_lt_length_iff.mpr at_
  change (es.map σ)[es.idxOf e]?.getD false=σ e
  rw [List.getElem?_eq_getElem (by simpa using j),List.getElem_map]
  exact congrArg σ (List.getElem_idxOf j)

end Paper7.NativeDfsNetwork.PortWords
#print axioms Paper7.NativeDfsNetwork.PortWords.spread_word
