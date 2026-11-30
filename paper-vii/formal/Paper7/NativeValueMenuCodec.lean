import Paper7.NativeValueMenuWeights
import Paper7.NativeValueChoiceUnique

/-! The polynomial budget checker accepts exactly one standard Boolean
witness for each actual screened tuple of the source DFS. The original
dense degree and masked costs are both charged and tested. -/
noncomputable section
namespace Paper7.NativeValueOracle.MenuCodec
open NativeDfsControl NativeDfsControl.Files NativeDfsBudget NativeDfsBudget.Masked NativeDfsBudget.Masked.Runtime
open NativePhysicalSlots NativePhysicalSlots.Packing NativeGraphLabels
open scoped BigOperators
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 800000

abbrev Frame_:=Cursor.Frame
def grid:ChoiceGrid.Grid Frame_:=⟨MenuWeights.src,fun f=>f.weights.length,Cursor.Frame.n⟩
def limits:ChoiceGrid.Limits grid:=⟨fun f i=>f.weights.get i,Cursor.Frame.m,MenuWeights.count_,MenuWeights.field 3,MenuWeights.field 4,MenuWeights.weight⟩
abbrev Guess (f:Frame_):=Fin (ChoiceGrid.N grid f)→Bool
def yes (f:Frame_) (x:Guess f):Bool:=ChoiceGrid.valid grid limits ⟨f,x⟩
def nums (f:Frame_) (x:Guess f):List ℕ:=ChoiceGrid.digits grid ⟨f,x⟩

theorem size (f:Frame_) (x:Guess f):(nums f x).length=f.weights.length:=List.length_ofFn

theorem costs (f:Frame_) (x:Guess f):
    (nums f x).sum=ChoiceGrid.degree_ grid ⟨f,x⟩ ∧ cost f.weights (nums f x)=ChoiceGrid.fee grid limits ⟨f,x⟩:=by
  constructor
  · unfold nums ChoiceGrid.digits ChoiceGrid.degree_;rw [List.sum_ofFn]
  · let val_:=fun j:Fin f.weights.length=>ChoiceGrid.value grid ⟨⟨f,x⟩,j⟩
    have h:=Rectangle.ofFn_cost (fun j:Fin f.weights.length=>f.weights.get j) val_
    rw [List.ofFn_get] at h;exact h

theorem original_pool (f:Frame_) (xs:List ℕ):
    xs.length=f.weights.length ∧ xs.sum≤f.m ∧ cost f.weights xs≤f.n ↔ ∃p:f.Pick,p.val.val=xs:=
  (membership f.weights xs f.n f.m).symm.trans (Masked.original ..)

theorem legal (f:Frame_) (x:Guess f):yes f x=true ↔ ChoiceGrid.All grid ⟨f,x⟩ ∧ ∃p:f.Pick,p.val.val=nums f x:=by
  have h:=costs f x
  change decide (ChoiceGrid.All grid ⟨f,x⟩ ∧ ChoiceGrid.degree_ grid ⟨f,x⟩≤f.m ∧ ChoiceGrid.fee grid limits ⟨f,x⟩≤f.n)=true ↔ _
  rw [decide_eq_true_eq,←h.1,←h.2,←original_pool];simp only [size,true_and]

theorem positive (f:Frame_) (i:Fin f.weights.length):1≤f.weights.get i:=by
  have mem:=List.get_mem f.weights i
  change f.weights.get i∈List.ofFn (@Masked.weight _ f.n (on (symbols (labels f.tag) f.d) f.d.val)) at mem
  obtain ⟨j,eq⟩:=List.mem_ofFn.mp mem
  rw [←eq,Masked.weight];split <;>simp [Rectangle.label]

theorem lengths (f:Frame_) (p:f.Pick):p.val.val.length=f.weights.length:=
  ((original_pool f p.val.val).mpr ⟨p,rfl⟩).1

def positions (f:Frame_) (p:f.Pick) (i:Fin f.weights.length):ℕ:=p.val.val.get (i.cast (lengths f p).symm)

theorem positions_list (f:Frame_) (p:f.Pick):List.ofFn (positions f p)=p.val.val:=by
  apply List.ext_getElem
  · rw [List.length_ofFn,lengths]
  · intro j hj hk;simp only [List.getElem_ofFn];rfl

theorem fits (f:Frame_) (p:f.Pick) (i:Fin f.weights.length):positions f p i≤f.n:=by
  have h:cost f.weights p.val.val≤f.n:=((original_pool f p.val.val).mpr ⟨p,rfl⟩).2.2
  have eq:=Rectangle.ofFn_cost (fun i:Fin f.weights.length=>f.weights.get i) (positions f p)
  rw [List.ofFn_get,positions_list] at eq
  have small:=Finset.single_le_sum (f:=fun i:Fin f.weights.length=>f.weights.get i*positions f p i)
    (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.le_mul_of_pos_left _ (positive f i)).trans (small.trans (eq.symm.le.trans h))

def code (f:Frame_) (p:f.Pick):Guess f:=ChoiceGrid.write grid f (positions f p)
theorem code_nums (f:Frame_) (p:f.Pick):nums f (code f p)=p.val.val:=by
  unfold nums ChoiceGrid.digits;rw [←positions_list f p];apply congrArg List.ofFn;funext j
  exact ChoiceGrid.recovered grid f (positions f p) j (fits f p j)
theorem code_yes (f:Frame_) (p:f.Pick):yes f (code f p)=true:=
  (legal f _).mpr ⟨ChoiceGrid.good grid f _ (fits f p),p,(code_nums f p).symm⟩

def decoded (f:Frame_) (x:{x:Guess f//yes f x=true}):f.Pick:=Classical.choose ((legal f x.val).mp x.property).2

theorem read_nums (f:Frame_) (x:{x:Guess f//yes f x=true}):(decoded f x).val.val=nums f x.val:=
  Classical.choose_spec ((legal f x.val).mp x.property).2

def equiv (f:Frame_):{x:Guess f//yes f x=true}≃f.Pick where
  toFun:=decoded f
  invFun:=fun p=>⟨code f p,code_yes f p⟩
  left_inv x:=by
    apply Subtype.ext
    have eq:positions f (decoded f x)=fun j=>ChoiceGrid.value grid ⟨⟨f,x.val⟩,j⟩:=by
      apply List.ofFn_inj.mp;exact (positions_list f _).trans (read_nums f x)
    change ChoiceGrid.write grid f (positions f (decoded f x))=x.val
    rw [eq];exact ChoiceGrid.unique grid ⟨f,x.val⟩ ((legal f x.val).mp x.property).1
  right_inv p:=Subtype.ext (Subtype.ext ((read_nums f _).trans (code_nums f p)))

theorem checker:Prints (ChoiceGrid.source grid) (fun v=>[yes v.1 v.2]):=ChoiceGrid.valid_file grid limits

end Paper7.NativeValueOracle.MenuCodec
#print axioms Paper7.NativeValueOracle.MenuCodec.equiv
#print axioms Paper7.NativeValueOracle.MenuCodec.checker
