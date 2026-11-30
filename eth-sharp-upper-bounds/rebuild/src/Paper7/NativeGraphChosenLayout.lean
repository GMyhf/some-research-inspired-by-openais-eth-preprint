import Paper7.NativeGraphSelectionState
import Paper7.NativeGraphActiveDegrees

/-! Score-minimization with the machine's explicit smallest-index tie
rule constructs the original incidence packing at every active depth,
using the rounded real degree ratio even for a nonzero remainder. -/
noncomputable section
namespace Paper7.NativeGraphLabels
open MainLayout MainConditional MainAverage PermissionUniversalBundleLabels NativePhysicalSlots.Packing NativePrinted
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {a E V B:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin B)
local notation "Jx" => Keys (Fin V) (Fin B)
local notation "W" => NativePhysicalSlots.Packing.Label a

theorem original_collision (δ:ℕ) (hl:∀j,Fintype.card {i:Fin E//x i=j}≤δ) (hr:∀j,Fintype.card {i:Fin E//y i=j}≤δ) (c:Class a):
    ((load (graphTag x y a) c:ℚ)-E/classes a)^2≤2*E*δ:=by
  let n:=V+B;let T:=test (T:=Fin a) (A:=Fin 64) x y
  have monotone (i:ℕ) (hi:i≤n):cost T (state x y a i)≤cost T (state x y a 0):=by
    induction i with
    | zero=>rfl
    | succ i ih=>exact (decreases x y i (by omega)).trans (ih (by omega))
  let label:Jx→W:=finalWord x y
  have last:state x y a n=(fun j=>some (label j)):=funext (fun j=>preserved x y n j (finSumFinEquiv j).isLt)
  let score':=(fun z:Jx→W=>∑e,(T e).eval (fun i=>z i.val))
  have start:cost T (state x y a 0)=mean score':=by
    unfold score';rw [mean_sum];exact Finset.sum_congr rfl (fun e _=>(T e).initial)
  have final_:cost T (state x y a n)=score' label:=by
    rw [last];exact Finset.sum_congr rfl (fun e _=>(T e).complete label)
  let obj:Scenarios (Fin a) (Fin 64) (Fin V) (Fin B)→ℚ:=fun z=>energy (joint x y z.1 z.2)
  have energy_:obj (keyMap label)≤mean obj:=by
    rw [←mean_equiv (keyMap (T:=Fin a) (A:=Fin 64) (V:=Fin V) (F:=Fin B)) obj]
    simp only [obj,sum_test,mean_sub,mean_const]
    apply sub_le_sub_right
    change score' label≤mean score';rw [←final_,←start];exact monotone n le_rfl
  let row:Fin V→W:=fun v=>label (.inl v);let col:Fin B→W:=fun v=>label (.inr v)
  rw [show load (graphTag x y a) c=SourceFilling.load (row∘x) (col∘y) c.1 c.2 from original_load ..,←SourceLabels.class_mass]
  have card:Fintype.card (MainLayout.Label (Fin a) (Fin 64))=classes a:=by
    simp only [MainLayout.Label,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,classes,NativePhysicalSlots.Packing.W,mul_pow]
  have fit:energy (joint x y row col)≤2*(E:ℚ)*δ:=
    energy_.trans ((incidence_energy x y δ δ hl hr).trans_eq (by simp only [Fintype.card_fin];push_cast;ring))
  have one:=energy_term (joint x y row col) (fun t=>(c.1 t,c.2 t))
  rw [card,Fintype.card_fin] at one
  exact one.trans fit

theorem packed (s δ depth:ℕ) (pos:0<δ) (large:6≤(s/δ).log2) (active:leafThreshold s (s/δ).log2<E)
    (hl:∀j,Fintype.card {i:Fin E//x i=j}≤NativePhysicalSlots.Packing.degree s δ)
    (hr:∀j,Fintype.card {i:Fin E//y i=j}≤NativePhysicalSlots.Packing.degree s δ):
    let a:=NativePrinted.exponent (s/δ).log2 depth;let tag:=graphTag x y a
    Function.Injective (placement tag) ∧ packets tag*2^a≤3*E ∧ 2*2^a≤NativePhysicalSlots.Packing.degree s δ ∧
    (∀d g,8*(Fintype.card (lane tag false d g)+Fintype.card (lane tag true d g))<E) ∧
    (∀i d,NativePhysicalSlots.rowTag (NativePhysicalSlots.symbols (labels tag) d) d.val (placement tag i).1 (placement tag i).2=finalWord x y (.inl (x i)) d ∧
    NativePhysicalSlots.colTag (NativePhysicalSlots.symbols (labels tag) d) d.val (placement tag i).1 (placement tag i).2=finalWord x y (.inr (y i)) d):=by
  let a:=NativePrinted.exponent (s/δ).log2 depth;let tag:=graphTag x y a
  obtain ⟨dens,axes,child⟩:=active_conditions s δ depth E pos large active
  have size:=volume tag _ (original_collision x y _ hl hr) dens axes
  refine ⟨unique tag,size,child,?_,port_labels tag⟩
  intro d g
  change 8*(Fintype.card (lane tag false d g)+Fintype.card (lane tag true d g))<E
  have row:64*Fintype.card (lane tag false d g)≤3*E:=(group_size tag false d g).trans size
  have col:64*Fintype.card (lane tag true d g)≤3*E:=(group_size tag true d g).trans size
  omega

end Paper7.NativeGraphLabels
#print axioms Paper7.NativeGraphLabels.packed
