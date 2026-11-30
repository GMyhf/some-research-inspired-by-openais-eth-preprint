import SharpFlowerTautTest
import SharpFlowerBareSchedule

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.NativeDfsLeaf.MaskFile (choose)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem records_nil {n : ℕ} (rows : List (Finset (Fin n))) :
    records rows=[] ↔ rows=[] := by
  cases rows with
  | nil => simp [records]
  | cons a qs =>
    change Fields.unary (bits a).length ++ (bits a ++ records qs)=[] ↔ _
    simp [Fields.unary]

namespace CleanBoot

def cleanState {n : ℕ} (todo acc : List (Finset (Fin (2*n)))) : Word :=
  pair (tally n) (pair (records todo) (records acc))

structure Tick where
  row : UnitsRequest
  todo : List (Finset (Fin (2*row.vars)))
  saved : List (Finset (Fin (2*row.vars)))

def Tick.input (x : Tick) : Word := false::cleanState (x.row.H::x.todo) x.saved
def Tick.add (x : Tick) :=
  if TautTest.bad x.row then x.saved else x.row.H::x.saved
def Tick.output (x : Tick) : Word := x.todo.isEmpty::cleanState x.todo x.add

/-- The actual ordinary scan inspects each physical signed mask and
removes exactly tautological masks, retaining empty clauses and old bytes. -/
theorem tick : Prints Tick.input Tick.output := by
  let s:=Tick.input
  have dec : Prints s (fun x=>pair (tally x.row.vars)
      (pair (pair x.row.input (records x.todo)) (records x.saved))) := dropOne _ _
  have p := (dec.first.both dec.second.first.first).then_ (TautTest.actual.reindex Tick.row)
  have acc : Prints s (fun x=>records x.add) := by
    apply (choose p dec.second.second (dec.second.first.first.both dec.second.second)).congr
    intro x
    by_cases h:TautTest.bad x.row <;> simp [Tick.add,records,UnitsRequest.input,h]
  have drop_ := dec.second.first.second
  have stop : Prints s (fun x=>[x.todo.isEmpty]) := by
    apply (drop_.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    cases x.todo <;> simp [records_nil]
  exact stop.append (dec.first.both (drop_.both acc))

end CleanBoot
open CleanBoot

def BareRaw.keptRow (x : BareRaw) (C : Finset (Fin (2*x.vars))) : Bool :=
  decide (¬TautTest.bad ⟨x.vars,C⟩)
def BareRaw.savedRows (x : BareRaw) (j : ℕ) :=
  ((x.rows.take j).filter x.keptRow).reverse
def BareRaw.clean_ (x : BareRaw) : BareRaw := ⟨x.vars,x.savedRows x.rows.length⟩
def BareRaw.live (x : BareRaw) (j : ℕ) : Word := cleanState (x.rows.drop j) (x.savedRows j)
def BareRaw.stage (x : BareRaw) (j : ℕ) (h:j<x.rows.length) : CleanBoot.Tick :=
  ⟨⟨x.vars,x.rows[j]⟩,x.rows.drop (j+1),x.savedRows j⟩

theorem BareRaw.event (x : BareRaw) (j : ℕ) (h:j<x.rows.length) :
    (x.stage j h).input=false::x.live j ∧
      (x.stage j h).output=decide (x.rows.length≤j+1)::x.live (j+1) := by
  have after : (x.stage j h).add=x.savedRows (j+1) := by
    simp only [stage,CleanBoot.Tick.add,savedRows,List.take_succ_eq_append_getElem h,List.filter_append,
      List.reverse_append,List.filter_cons,List.filter_nil,keptRow]
    by_cases bad:TautTest.bad ⟨x.vars,x.rows[j]⟩ <;> simp [bad]
  have stop : (x.rows.drop (j+1)).isEmpty=decide (x.rows.length≤j+1) := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff,List.drop_eq_nil_iff,decide_eq_true_eq]
  constructor
  · change false::cleanState (x.rows[j]::x.rows.drop (j+1)) (x.savedRows j)=_
    rw [←List.drop_eq_getElem_cons h]
    rfl
  · change (x.rows.drop (j+1)).isEmpty::
      cleanState (x.rows.drop (j+1)) (x.stage j h).add=_
    rw [stop,after]
    rfl

private theorem begin_ : Prints BareRaw.input (fun x=>x.live 0) := by
  let s:=BareRaw.input
  have n : Prints s (fun x=>tally x.vars) := fst_ _ _
  have data : Prints s (fun x=>records x.rows) := snd_ _ _
  exact n.both (data.both (constant s []))

private theorem end_ : Prints (fun x : BareRaw=>x.live x.rows.length) (fun x=>x.clean_.input) :=
  (fst_ (fun x : BareRaw=>tally x.vars)
    (fun x=>pair (records (x.rows.drop x.rows.length)) (records (x.savedRows x.rows.length)))).both
    (snd_ (fun x : BareRaw=>tally x.vars)
      (fun x=>pair (records (x.rows.drop x.rows.length)) (records (x.savedRows x.rows.length)))).second

private theorem raise_radius {D : Decider} {o : Fin D.k} {x y} {t P Q : ℕ}
    (ret : FileCall.Returns D o x y t P) (h : P≤Q) : FileCall.Returns D o x y t Q := by
  refine ⟨ret.1,ret.2.1,ret.2.2.1,?_⟩
  intro j hj i
  have v := ret.2.2.2 j hj i
  exact ⟨by have bound := v.1; omega,by have bound := v.2; omega⟩
namespace CleanBoot

/-- Whole nonempty raw-row filtering loop, actual ordinary boot, nested
stage charges and all-prefix radius. Empty raw input is a separate trivial
copy path, not a zero-step false-to-true controller premise. -/
theorem nonempty_filter :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e B b C c : ℕ, ∀ x : BareRaw, 0<x.rows.length →
    let N:=x.rows.length
    let pre:=B*(x.input.length+1)^b
    let post:=C*((x.live N).length+1)^c
    let fix:=K*((x.live 0).length+(x.live N).length+1)^e
    let T:=fun j=>A*((false::x.live j).length+1)^a
    ∃ t≤pre+1+fix+spent x.live T N+1+post,
      FileCall.Returns Z o (Fields.word x.input) (Fields.word x.clean_.input) t
        (max pre (max (max fix (spaceAt x.live T N)) post)) := by
  classical
  obtain ⟨D,d,A,a,one⟩ := tick.returns
  obtain ⟨E,e,K,k,walk⟩ := original D d
  obtain ⟨P,p,B,b,front⟩ := forward begin_ E e
  obtain ⟨Q,q,C,c,back⟩ := end_.returns
  refine ⟨call P p Q,slot p q,A,a,K,k,B,b,C,c,?_⟩
  intro x pos
  let N := x.rows.length
  let T := fun j=>A*((false::x.live j).length+1)^a
  let b0 := fun j=>decide (N≤j)
  have steps (j : ℕ) (hj:j<N) : ∃ t≤T j,
      FileCall.Returns D d (Fields.word (false::x.live j))
        (Fields.word (b0 (j+1)::x.live (j+1))) t t := by
    obtain ⟨t,ht,ret⟩ := one (x.stage j hj)
    rw [(x.event j hj).1] at ret ht
    rw [(x.event j hj).2] at ret
    exact ⟨t,ht,ret⟩
  let S j:=if h:j<N then (steps j h).choose else 0
  have cert : Runs D d N x.live S S b0 := by
    refine ⟨by simp [b0,N,pos.ne'],by simp [b0],?_⟩
    intro j hj
    exact ⟨by simp [b0,not_le.mpr hj],by simpa only [S,dif_pos hj] using (steps j hj).choose_spec.2⟩
  -- A fixed radius majorant follows by replaying the very same stage
  -- at the predefined local bound, not by materializing the trace.
  have time : spent x.live S N≤spent x.live T N :=
    ETHSharpOuter.PhysicalGreedy.spent_mono _ (fun j hj=>by
      simpa only [S,dif_pos hj] using (steps j hj).choose_spec.1)
  have each (j : ℕ) (h:j<N) : S j≤T j := by simpa only [S,dif_pos h] using (steps j h).choose_spec.1
  -- Use the standard FileCall radius weakening on each exact step,
  -- while retaining its true executed time.
  have cert' : Runs D d N x.live S T b0 := by
    refine ⟨cert.1,cert.2.1,?_⟩
    intro j hj
    obtain ⟨legal,ret⟩ := cert.2.2 j hj
    exact ⟨legal,raise_radius ret (each j hj)⟩
  obtain ⟨u,hu,ret⟩ := walk N x.live S T b0 cert'
  obtain ⟨v,hv,ret'⟩ := front x (Fields.word (x.live N)) u _ ret
  obtain ⟨m,hm,ret''⟩ := back x
  have post : m≤C*((x.live N).length+1)^c := hm
  have ret''' : FileCall.Returns Q q (Fields.word (x.live N)) (Fields.word x.clean_.input) m
      (C*((x.live N).length+1)^c) := raise_radius ret'' post
  obtain ⟨s,hs,out⟩ := FileCall.executed P p Q q _ _ _ v m _ _ ret' ret'''
  refine ⟨s,?_,?_⟩
  · change v≤B*(x.input.length+1)^b+1+u at hv
    change u≤K*((x.live 0).length+(x.live N).length+1)^k+spent x.live S N at hu
    change s≤v+1+m at hs
    change s≤B*(x.input.length+1)^b+1+
      K*((x.live 0).length+(x.live N).length+1)^k+spent x.live T N+1+
      C*((x.live N).length+1)^c
    omega
  · simpa only [max_assoc] using out

open Paper7.MainSparse in
theorem exact_keep (x : BareRaw) :
    relabelRows x.clean_.rows=keep (relabelRows x.rows) := by
  change relabelRows (x.savedRows x.rows.length)=keep (relabelRows x.rows)
  ext C
  let q := C.map (actualLitEquiv x.vars).symm.toEmbedding
  have eq : transportClause (actualLitEquiv x.vars) q=C := clause_roundtrip C
  rw [←eq]
  have check := TautTest.exact_source_taut ⟨x.vars,q⟩
  simp only [BareRaw.savedRows,List.take_length,List.mem_reverse,List.mem_filter,
    BareRaw.keptRow,decide_eq_true_eq,keep,Finset.mem_filter,relabel_mem]
  rw [←check]

#print axioms tick
#print axioms nonempty_filter
#print axioms exact_keep
end CleanBoot
end ETHSharpOuter.SparseDfs.Flower

