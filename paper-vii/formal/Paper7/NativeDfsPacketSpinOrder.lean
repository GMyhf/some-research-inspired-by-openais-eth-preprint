import Paper7.NativeDfsOrderedPortFilters
import Paper7.NativeDfsScatteredFile
/-! The packed spin word of a newly created right vertex is precisely
the subsequence of parent row slots and then parent column slots
identified by its two physically regenerated membership masks. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativeGraphLabels NativeDfsNetwork.Scan PortWords
variable {E V H a:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin H) (d:Fin a) (g:Fin 64)
local notation "r₀" => rowGroup x y d
local notation "c₀" => colGroup x y d
local notation "loc₀" => placement (graphTag x y a)

abbrev edges:=childE x y r₀ c₀ g
abbrev owner:=rightID x y r₀ c₀ g loc₀

theorem left_owner (j:Fin (amount (r₀∘x) g)):
    owner x y d g (Fin.castAdd (amount (c₀∘y) g) j)=(loc₀ ((number (r₀∘x) g).symm j).val).1:=by
  let t:={e:Fin E//r₀ (x e)=g};let v:t:=(number (r₀∘x) g).symm j;let N:=halfNumber x y r₀ c₀ g
  have eq:N (.inl v)=Fin.castAdd (amount (c₀∘y) g) j:=congrArg (Fin.castAdd _) ((number (r₀∘x) g).apply_symm_apply j)
  rw [←eq];change (loc₀ (halfEdge (N.symm (N (Sum.inl v))))).1=_;rw [Equiv.symm_apply_apply];rfl

theorem right_owner (j:Fin (amount (c₀∘y) g)):
    owner x y d g (Fin.natAdd (amount (r₀∘x) g) j)=(loc₀ ((number (c₀∘y) g).symm j).val).1:=by
  let t:={e:Fin E//c₀ (y e)=g};let v:t:=(number (c₀∘y) g).symm j;let N:=halfNumber x y r₀ c₀ g
  have eq:N (.inr v)=Fin.natAdd (amount (r₀∘x) g) j:=congrArg (Fin.natAdd _) ((number (c₀∘y) g).apply_symm_apply j)
  rw [←eq];change (loc₀ (halfEdge (N.symm (N (Sum.inr v))))).1=_;rw [Equiv.symm_apply_apply];rfl

def hits (p:Fin (packets (graphTag x y a))):Fin (E+E)→Bool:=Fin.append (present false x y d g p) (present true x y d g p)

def leftSpin (σ:Fin (edges x y d g)→Bool):Fin E→Bool:=sideSpin (r₀∘x) g (σ∘Fin.castAdd (amount (c₀∘y) g))
def rightSpin (σ:Fin (edges x y d g)→Bool):Fin E→Bool:=sideSpin (c₀∘y) g (σ∘Fin.natAdd (amount (r₀∘x) g))
def fullSpin (σ:Fin (edges x y d g)→Bool):Fin (E+E)→Bool:=Fin.append (leftSpin x y d g σ) (rightSpin x y d g σ)

theorem section_word (p:Fin (packets (graphTag x y a))) (σ:Fin (edges x y d g)→Bool):
    word (owner x y d g) p σ=(slots (present false x y d g p)).map (leftSpin x y d g σ)++
       (slots (present true x y d g p)).map (rightSpin x y d g σ):=by
  let pk:=fun j:Fin E=>decide ((loc₀ j).1=p)
  have lhs (j:Fin E):(flag (r₀∘x) g j && pk j)=present false x y d g p j:=by
    apply Bool.eq_iff_iff.mpr;simp only [flag,pk,present,Bool.and_eq_true,decide_eq_true_eq];exact and_comm
  have rhs (j:Fin E):(flag (c₀∘y) g j && pk j)=present true x y d g p j:=by
    apply Bool.eq_iff_iff.mpr;simp only [flag,pk,present,Bool.and_eq_true,decide_eq_true_eq];exact and_comm
  let l:=σ∘Fin.castAdd (amount (c₀∘y) g);let r:=σ∘Fin.natAdd (amount (r₀∘x) g)
  have L:=subsection (r₀∘x) g pk l;have R:=subsection (c₀∘y) g pk r
  rw [funext lhs] at L;rw [funext rhs] at R
  unfold word;rw [←all_slots,List.ofFn_add,List.flatten_append]
  apply congrArg₂ List.append
  · apply Eq.trans _ L;apply congrArg List.flatten;apply congrArg List.ofFn;funext i
    change (if decide (owner x y d g (Fin.castAdd _ i)=p) then [_] else [])=_;rw [left_owner];rfl
  · apply Eq.trans _ R;apply congrArg List.flatten;apply congrArg List.ofFn;funext i
    change (if decide (owner x y d g (Fin.natAdd _ i)=p) then [_] else [])=_;rw [right_owner];rfl

theorem paired_slots (l r:Fin E→Bool) (Y X:Fin E→Bool):
    (slots (Fin.append l r)).map (Fin.append Y X)=(slots l).map Y++(slots r).map X:=by
  rw [←all_slots,←all_slots l,←all_slots r,List.ofFn_add,List.flatten_append]
  change (List.ofFn (fun i:Fin E=>if Fin.append l r (Fin.castAdd E i) then [Fin.append Y X (Fin.castAdd E i)] else [])).flatten++
    (List.ofFn (fun i:Fin E=>if Fin.append l r (Fin.natAdd E i) then [Fin.append Y X (Fin.natAdd E i)] else [])).flatten=_
  simp only [Fin.append_left,Fin.append_right]

def query (p:Fin (packets (graphTag x y a))) (σ:Fin (edges x y d g)→Bool):Scatter.Input:=
  ⟨E+E,hits x y d g p,fun j=>fullSpin x y d g σ (physical (hits x y d g p) j)⟩

theorem input_word (p:Fin (packets (graphTag x y a))) (σ:Fin (edges x y d g)→Bool):
    (query x y d g p σ).source=NativeDfsControl.Files.pair (masks x y d g p) (word (owner x y d g) p σ):=by
  apply congrArg₂ NativeDfsControl.Files.pair
  · let l:=present false x y d g p;let r:=present true x y d g p
    change List.ofFn (Fin.append l r)=List.ofFn l++List.ofFn r
    rw [List.ofFn_add];change List.ofFn (fun i=>Fin.append l r (Fin.castAdd E i))++List.ofFn (fun i=>Fin.append l r (Fin.natAdd E i))=_
    simp only [Fin.append_left,Fin.append_right]
  · let f:=hits x y d g p;let z:=fullSpin x y d g σ
    have flat:List.ofFn (fun j=>z (physical f j))=(slots f).map z:=by
      change List.ofFn (z∘physical f)=_;rw [←List.map_ofFn];exact congrArg (List.map z) (List.ofFn_get (slots f))
    exact flat.trans ((paired_slots (present false x y d g p) (present true x y d g p) _ _).trans (section_word x y d g p σ).symm)
end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.input_word
