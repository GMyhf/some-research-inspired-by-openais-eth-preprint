import Paper7.NormalBarrierSparseWalshCITapeRawJobs

/-! Physical channel labels are seed-major and mask-minor. Within a
channel the binary bin label is the position in the actual Walsh
cube order. All three finite loops are derived from the emitted file. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RawJobs
open NativeDfsControl.Files NativeBinary QuadraticVerifier QuotientRecovery TraceSlices FastWalsh WalshTape Condenser Storage TapeSeed

theorem row_fn {t:ℕ} (p:Origin) (c i n:ℕ) (f:Fin n→FinitePrecision.Word (p.B t+1)):
    row p c i (List.ofFn f)=List.ofFn (fun j=>Raw.mk p c (i+j.val) (f j)) := by
  induction n generalizing i with
  | zero=>simp [row]
  | succ n ih=>
    rw [List.ofFn_succ,List.ofFn_succ];simp only [row,Fin.val_zero,Nat.add_zero]
    rw [ih];apply congrArg (List.cons _);apply congrArg List.ofFn;funext j
    simp only [Fin.val_succ];congr 1;omega

theorem all_fn {t:ℕ} (p:Origin) (c n:ℕ) (f:Fin n→List (FinitePrecision.Word (p.B t+1))):
    all_ p c (List.ofFn f)=(List.ofFn (fun j=>row p (c+j.val) 0 (f j))).flatten := by
  induction n generalizing c with
  | zero=>simp [all_]
  | succ n ih=>
    rw [List.ofFn_succ,List.ofFn_succ];simp only [all_,List.flatten_cons,Fin.val_zero,Nat.add_zero]
    rw [ih];apply congrArg (List.append _);apply congrArg List.flatten;apply congrArg List.ofFn;funext j
    simp only [Fin.val_succ];congr 1;omega

theorem append {t:ℕ} (p:Origin) (c:ℕ) (a b:List (List (FinitePrecision.Word (p.B t+1)))):
    all_ p c (a++b)=all_ p c a++all_ p (c+a.length) b := by
  induction a generalizing c with
  | nil=>simp [all_]
  | cons q rs ih=>
    simp only [List.cons_append,all_,ih,List.length_cons,List.append_assoc]
    rw [show c+1+rs.length=c+(rs.length+1) by omega]

theorem grid {t:ℕ} (p:Origin) (c k n:ℕ) (f:Fin n→List (List (FinitePrecision.Word (p.B t+1)))) (width:∀i,(f i).length=k):
    all_ p c (List.ofFn f).flatten=(List.ofFn (fun j=>all_ p (c+j.val*k) (f j))).flatten := by
  induction n generalizing c with
  | zero=>simp [all_]
  | succ n ih=>
    rw [List.ofFn_succ,List.ofFn_succ];simp only [List.flatten_cons,Fin.val_zero,Nat.zero_mul,Nat.add_zero]
    rw [append,width,ih _ _ (fun j=>width j.succ)]
    apply congrArg (List.append _);apply congrArg List.flatten;apply congrArg List.ofFn;funext j
    simp only [Fin.val_succ,Nat.add_mul,one_mul];congr 1;omega

def signal {t:ℕ} (p:Origin) (j:Fin (2^(p.degree t))) (f:Fin (p.v+1)) : X (p.B t)→Bool:=
  fun a=>extended (predicate p.c) (matrixAddress (p.lib t)[j.val] (flagAt f) a)
def raw {t:ℕ} (p:Origin) (j:Fin (2^(p.degree t))) (f:Fin (p.v+1)) (i:Fin (2^(p.B t))):ℤ:=
  coefficient (indicator (signal p j f)) (Coordinates.big (p.B t) i.val)
def item {t:ℕ} (p:Origin) (j:Fin (2^(p.degree t))) (f:Fin (p.v+1)) (i:Fin (2^(p.B t))):Raw t:=
  ⟨p,j.val*(p.v+1)+f.val,i.val,(raw p j f i:FinitePrecision.Word (p.B t+1))⟩
theorem packed_value {t:ℕ} (p:Origin) (j:Fin (2^(p.degree t))) (f:Fin (p.v+1)):
    zrow (signal p j f)=List.ofFn (fun i=>(raw p j f i:FinitePrecision.Word (p.B t+1))) := by
  rw [zrow,Coordinates.cube_order,←List.map_coe_finRange,List.map_map,List.map_map,List.ofFn_eq_map];rfl

theorem enumerated (p:Origin) (t:ℕ):jobs p t=
    (List.ofFn (fun j:Fin (2^(p.degree t))=>(List.ofFn (fun f:Fin (p.v+1)=>List.ofFn (item p j f))).flatten)).flatten := by
  let q:=2^(p.degree t);let v:=p.v+1
  let F:=fun (j:Fin q) (f:Fin v)=>zrow (signal p j f)
  have fs:values p t=(List.ofFn (fun j:Fin q=>List.ofFn (F j))).flatten:=by
    simp only [values,TapeMeasure.channels,Storage.seeds,←flags_eq,List.flatMap_def,List.map_ofFn,Function.comp_def,F]
    rw [List.map_flatten];simp only [List.map_ofFn,Function.comp_def];rfl
  rw [jobs,fs,grid p 0 v q _ (fun j=>List.length_ofFn)]
  apply congrArg List.flatten;apply congrArg List.ofFn;funext j
  rw [all_fn];apply congrArg List.flatten;apply congrArg List.ofFn;funext f
  dsimp only [F];rw [packed_value,row_fn]
  apply congrArg List.ofFn;funext i;simp only [zero_add,item];rfl

theorem true_value {t:ℕ} (p:Origin) (j:Fin (2^(p.degree t))) (f:Fin (p.v+1)) (i:Fin (2^(p.B t))):
    (item p j f i).weight=raw p j f i:=TapeCoefficient.decode .. 

end Paper7.NormalBarrier.SparseWalshCI.RawJobs
#print axioms Paper7.NormalBarrier.SparseWalshCI.RawJobs.enumerated

