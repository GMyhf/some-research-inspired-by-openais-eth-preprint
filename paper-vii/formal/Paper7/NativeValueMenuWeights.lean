import Paper7.NativeValueChoiceBudgets
import Paper7.NativeDfsMaskedRuntime

/-! Ordinary reading of each original disabled/enabled mode weight.
The same two real packet label digits used by the DFS determine its
static weight; a disabled coefficient costs the entire budget plus one. -/
noncomputable section
namespace Paper7.NativeValueOracle.MenuWeights
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativePhysicalSlots.Stream NativeBinary
open NativeDfsBudget NativeDfsBudget.Bank NativeDfsBudget.Masked NativeDfsBudget.Masked.Runtime NativeDfsBudget.Masked.Runtime.Cursor
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages ReductionLanguages
open PermissionBareRecordRelation Public
open scoped Classical
set_option maxHeartbeats 700000
attribute [local irreducible] Prints Computes

def src (f:Cursor.Frame):Files.Word:=(Cursor.Visit.mk f 0).source
abbrev cap (f:Cursor.Frame):ℕ:=rad_ f.tag f.d f.n f.m
abbrev Index:=Σf:Cursor.Frame,Fin f.weights.length
def Index.file (u:Index):Files.Word:=pair (src u.1) (tally u.2.val)
abbrev Try:=Σu:Index,Fin (cap u.1)
def Try.file (t:Try):Files.Word:=pair (Index.file t.1) (tally t.2.val)
def coeff (u:Index):ℕ:=u.1.weights.get u.2

theorem field (j:Fin 5):Prints src (fun f=>tally (f.values j)):=raw_field Cursor.Frame.values (fun f:Cursor.Frame=>f.saved 0) (by decide) j

theorem count_:Prints src (fun f=>tally f.weights.length):=by
  apply (Files.term src (by decide:5≤252) Cursor.Frame.values field D).congr;intro f;apply congrArg tally
  exact (D_eq ..).trans (length_static f.tag f.d f.n).symm

theorem radix_:Prints src (fun f=>tally (cap f)):=by
  apply (Files.term src (by decide:5≤252) Cursor.Frame.values field Q).congr;intro f;exact congrArg tally (Q_eq ..)

def values (t:Try):Fin 7→ℕ:=Fin.append t.1.1.values ![t.1.2.val,t.2.val]
def pred:Rel 7:=
  let B:Term 7:=.var 0;let L:Term 7:=.var 1;let R:Term 7:=.var 2;let n:Term 7:=.var 3;let m:Term 7:=.var 4
  let q:=((((B.times ((Term.constant 2).times R)).times n).plus n).plus m).plus (.constant 4)
  static_ B L R n q (Micro.W q (.var 5) (.var 6))

theorem truth (t:Try) (ram:ℤ→Bool) (lim:ℕ):pred.holds (values t) ram lim ↔ coeff t.1=t.2.val:=by
  let f:=t.1.1;let q:=cap f
  let addr:=weightsAt q t.1.2.val t.2.val
  have from_:(pred.holds (values t) ram lim) ↔ data q f.weights addr:=by
    unfold pred;rw [statics _ _ _ _ _ _ _ _ _ f.tag f.d rfl rfl rfl,Micro.W_value]
    simp only [Term.plus,Term.times_value,Term.eval,Bin.eval];rfl
  rw [from_];let ok:=root_ok f.tag f.d f.n f.m
  constructor
  · rintro ⟨i,k,seen,equal⟩
    have small:k<q:=ok.2.1 k (List.mem_of_getElem? seen)
    obtain ⟨ii,kk⟩:t.1.2.val=i ∧ t.2.val=k:=(read_weight t.2.isLt small).mp equal
    subst i;rw [List.getElem?_eq_getElem t.1.2.isLt] at seen
    exact (Option.some.inj seen).trans kk.symm
  · intro eq;exact ⟨t.1.2.val,coeff t.1,List.getElem?_eq_getElem t.1.2.isLt,congrArg (weightsAt q t.1.2.val) eq.symm⟩

theorem flag:Prints Try.file (fun t=>[decide (coeff t.1=t.2.val)]):=by
  let s:=Try.file;let p:=copy s;let b:=fun t:Try=>t.1.1
  have all_ (j:Fin 7):Prints s (fun t=>tally (values t j)):=by
    refine Fin.addCases (m:=5) (n:=2) (fun i=>?_) (fun k=>?_) j
    · apply (p.first.first.then_ ((field i).reindex b)).congr;intro t;apply congrArg tally;exact (Fin.append_left ..).symm
    · fin_cases k
      · exact p.first.second
      · exact p.second
  let pre:=Files.frame s (by decide:7≤252) values (fun _=>[]) all_ (constant s [])
  let plan:=switch pred (literal [true]) (literal [false])
  obtain ⟨D,o,H,K,e,clk,get⟩:=physical (by decide:7≤252) (.empty:Family 7) plan (.constant 1) (.constant 0)
  apply pre.raw clk;intro t;apply (get (values t) [] (show 0<1 by decide)).trans
  unfold plan;rw [switch_,literal_,literal_]
  by_cases yes:coeff t.1=t.2.val
  · rw [if_pos ((truth t ..).mpr yes),decide_eq_true yes]
  · rw [if_neg (fun hx=>yes ((truth t ..).mp hx)),decide_eq_false yes]

theorem weight:Prints Index.file (fun u=>tally (coeff u)):=by
  let s:=Try.file
  have piece:Prints s (fun t=>if coeff t.1=t.2.val then tally t.2.val else []):=by
    apply (MaskFile.choose flag (copy s).second (constant s [])).congr;intro t
    simp only [decide_eq_true_eq]
  have count:= (copy Index.file).first.then_ (radix_.reindex Sigma.fst)
  have built:=ChoiceGrid.sum_file (fun (u:Index) (k:Fin (cap u.1))=>if coeff u=k.val then k.val else 0) count
    (piece.congr (fun t=>by dsimp only;by_cases h:coeff t.1=t.2.val <;>simp [h,tally]))
  apply built.congr;intro u;apply congrArg tally
  let ok:=root_ok u.1.tag u.1.d u.1.n u.1.m
  let j:Fin (cap u.1):=⟨coeff u,ok.2.1 _ (List.get_mem ..)⟩
  have mask (k:Fin (cap u.1)):(if coeff u=k.val then k.val else 0)=(if k=j then coeff u else 0):=by
    by_cases eq:k=j
    · subst k;simp [j]
    · rw [if_neg eq,if_neg (fun h=>eq (Fin.ext h.symm))]
  rw [funext mask];simp

end Paper7.NativeValueOracle.MenuWeights
#print axioms Paper7.NativeValueOracle.MenuWeights.weight
