import Paper7.NativeDfsSplitRanks

/-! A vertex word reads the child edge assignment in increasing edge
order. An increasing enumeration of exactly its incident edges gives
the very same word, with no permutation or implicit port convention. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PortWords
open NativePhysicalSlots PermissionExposedCompactRank

def incidents (x:Fin E→Fin V) (v:Fin V) (e:Fin E):Bool:=decide (x e=v)
def edgeAt (x:Fin E→Fin V) (v:Fin V) (j:Fin (slots (incidents x v)).length):{e:Fin E//x e=v}:=
  ⟨physical (incidents x v) j,by simpa only [incidents,decide_eq_true_eq] using occupied (incidents x v) j⟩

theorem edge_strict (x:Fin E→Fin V) (v:Fin V):StrictMono (edgeAt x v):=by
  intro i j side
  exact List.pairwise_iff_get.mp ((List.pairwise_lt_finRange E).filter (incidents x v)) i j side

theorem edge_onto (x:Fin E→Fin V) (v:Fin V):Function.Surjective (edgeAt x v):=by
  intro e;have h:incidents x v e.val=true:=decide_eq_true e.property
  exact ⟨ordinal _ _ h,Subtype.ext (occupied_ordinal ..)⟩

theorem numbered (t:Fin E→Fin G) (g:Fin G):StrictMono (number t g):=by
  intro i j lower
  change (number t g i).val < (number t g j).val
  rw [←rank_of_name,←rank_of_name]
  exact ordered _ lower (by simp only [extendFlags,dif_pos i.val.isLt,flag,decide_eq_true_eq];exact i.property)

def word (x:Fin E→Fin V) (v:Fin V) (σ:Fin E→Bool):List Bool:=(slots (incidents x v)).map σ

theorem transport (x:Fin E→Fin V) (v:Fin V) (y:Fin H→Fin B) (b:Fin B)
    (n:{e:Fin E//x e=v}→{f:Fin H//y f=b}) (sorted:StrictMono n) (onto:Function.Surjective n) (σ:Fin H→Bool):
    word y b σ=List.ofFn (fun i=>σ (n (edgeAt x v i)).val):=by
  let f:(i:Fin (slots (incidents x v)).length)→Fin H:=fun i=>(n (edgeAt x v i)).val
  have seq:List.Sorted (·<·) (List.ofFn f):=List.pairwise_ofFn.mpr (fun _ _ ij=>sorted (edge_strict x v ij))
  have orig:List.Sorted (·<·) (slots (incidents y b)):=(List.pairwise_lt_finRange H).filter _
  have eq:List.ofFn f=slots (incidents y b):=by
    apply List.Sorted.eq_of_mem_iff seq orig;intro p;rw [List.mem_ofFn,member]
    constructor
    · rintro ⟨i,rfl⟩;exact decide_eq_true (n (edgeAt x v i)).property
    · intro h;have live:y p=b:=of_decide_eq_true h
      obtain ⟨e,hit⟩:=onto ⟨p,live⟩;obtain ⟨i,rfl⟩:=edge_onto x v e
      exact ⟨i,congrArg Subtype.val hit⟩
  unfold word;rw [←eq,List.map_ofFn];rfl
end Paper7.NativeDfsNetwork.PortWords
#print axioms Paper7.NativeDfsNetwork.PortWords.transport
