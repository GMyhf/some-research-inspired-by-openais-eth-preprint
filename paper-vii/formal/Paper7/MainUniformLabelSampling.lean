import Paper7.MainUniformLabelTables

/-! One ordinary program evaluates the true, padded conditional score
of the finite test table, including all four-word completions and every
test. Its input is just the table and the current assignment bytes. -/
noncomputable section
namespace Paper7.MainUniform.Labels
open NativeDfsControl NativeDfsControl.Files Numbers MainConditional
open scoped BigOperators

theorem sumFin {α:Type} (s:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→ℕ)
    (pos:∀x,0<n x) (limit:N s n)
    (entry:N (fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val)) (fun p=>f p.1 p.2)):
    N s (fun x=>∑i,f x i):=by
  let phi:=fun x=>expand (f x)
  have fields:N (fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val)) (fun p=>phi p.1 p.2.val):=
    entry.congr (fun p=>congrArg tally (expanded (f p.1) p.2).symm)
  apply (Loops.sum s n phi pos limit fields).congr;intro x
  dsimp only
  rw [←Fin.sum_univ_eq_sum_range (phi x) (n x)]
  simp only [phi,expanded]

structure Assigned where
  c : Table
  p : State (Fin c.keys) (Fin c.words)
def Assigned.file (a:Assigned):Word:=pair a.c.file (a.c.state a.p)

abbrev RowRequest:=Σa:Assigned,Fin a.c.tests
def rowRequest (a:RowRequest):Word:=pair a.1.file (tally a.2.val)
abbrev Trial:=Σe:RowRequest,Fin (e.1.c.words^4)
def trial (z:Trial):Word:=pair (rowRequest z.1) (tally z.2.val)
def trialWord (z:Trial):Fin 4→Fin z.1.1.c.words:=finFunctionFinEquiv.symm z.2

theorem sample_digit (j:Fin 4):N trial (fun z=>(z.1.1.c.member_ z.1.1.p z.1.2 (trialWord z) j).val):=by
  let C:=fun z:Trial=>z.1.1.c
  let e:=fun z:Trial=>z.1.2
  let p:=fun z:Trial=>z.1.1.p
  have src:= (copy trial).computes
  have data_:Computes trial (fun z=>(C z).file):=src.first.first.first
  have idx:N trial (fun z=>(e z).val):=src.first.second
  have w:N trial (fun z=>(C z).words):=Table.ix _ C data_ 1
  let ks (i:Fin 4):=Table.scoped_key trial C e i data_ idx
  let digit (i:Fin 4):N trial (fun z=>(trialWord z i).val):=
    Table.digit _ _ _ i (fun z=>(C z).positive) w src.second
  let target:=fun z=>(C z).key (e z) j
  have value_:=Table.lookup trial C p target src.first.first.second w (ks j)
  have base:N trial (fun z=>(trialWord z ((C z).representative (e z) (target z))).val):=by
    apply (chooseN (equals (ks 0) (ks j)) (digit 0)
      (chooseN (equals (ks 1) (ks j)) (digit 1) (chooseN (equals (ks 2) (ks j)) (digit 2) (digit 3)))).congr
    intro z
    dsimp only
    simp only [Instance.representative,target,decide_eq_true_eq,Fin.val_inj]
    by_cases a:(C z).key (e z) 0=(C z).key (e z) j
    · rw [if_pos a,if_pos a]
    by_cases b:(C z).key (e z) 1=(C z).key (e z) j
    · rw [if_neg a,if_neg a,if_pos b,if_pos b]
    by_cases d:(C z).key (e z) 2=(C z).key (e z) j
    · rw [if_neg a,if_neg a,if_neg b,if_neg b,if_pos d,if_pos d]
    · rw [if_neg a,if_neg a,if_neg b,if_neg b,if_neg d,if_neg d]
  apply (chooseN (lt_ (const trial 0) value_) (minus value_ (const trial 1)) base).congr
  intro z;change tally (if decide (0<Table.optionCode (p z (target z))) then Table.optionCode (p z (target z))-1
    else (trialWord z ((C z).representative (e z) (target z))).val)=
    tally (((p z (target z)).getD ((trialWord z) ((C z).representative (e z) (target z)))).val)
  cases p z (target z) <;> simp [Table.optionCode]

theorem sample_value:N trial (fun z=>z.1.1.c.table z.1.2 (z.1.1.c.member_ z.1.1.p z.1.2 (trialWord z))):=by
  let ctx:Computes trial (fun z=>z.1.1.c.file):=(copy trial).computes.first.first.first
  exact Table.cost trial _ _ _ ctx (copy trial).computes.first.second sample_digit

theorem row:N rowRequest (fun v=>v.1.c.row v.1.p v.2):=by
  let sum_:=sumFin rowRequest (fun v=>v.1.c.words^4)
    (fun v z=>v.1.c.table v.2 (v.1.c.member_ v.1.p v.2 (finFunctionFinEquiv.symm z)))
    (fun v=>Nat.pow_pos v.1.c.positive) (timesPower 4 (Table.ix _ _ (copy rowRequest).computes.first.first 1)) sample_value
  apply sum_.congr;intro v
  apply congrArg tally
  exact finFunctionFinEquiv.symm.sum_comp (fun w=>v.1.c.table v.2 (v.1.c.member_ v.1.p v.2 w))

theorem score:N Assigned.file (fun a=>a.c.score a.p):=
  sumFin Assigned.file _ _ (fun a=>a.c.tests_pos) (Table.ix _ _ (copy Assigned.file).computes.first 2) row

end Paper7.MainUniform.Labels
#print axioms Paper7.MainUniform.Labels.sample_value
#print axioms Paper7.MainUniform.Labels.score
