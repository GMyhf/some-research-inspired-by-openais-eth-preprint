import Paper7.MainUniformScopeRows

/-! A deterministic preparer builds the complete integer test file
from the unlabelled occurrence list, including its two key tables
and all four-word collision values. -/
noncomputable section
namespace Paper7.MainUniform.Scope
open NativeDfsControl NativeDfsControl.Files Numbers Labels

theorem split_fin {m n:ℕ} (a:Fin (m*n)) (hm:0<m) (hn:0<n):
    split m n hm hn a.val=finProdFinEquiv.symm a:=by
  obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective a
  rw [split_rank,Equiv.symm_apply_apply]
namespace Input

abbrev KeyIndex:=Σc:Input,Fin (c.vis*4)
def keyFile (z:KeyIndex):Word:=pair z.1.file (tally z.2.val)
theorem key_row:N keyFile (fun z=>z.1.db.keysAt z.2):=by
  let c:=fun z:KeyIndex=>z.1
  let pos:=fun z:KeyIndex=>finProdFinEquiv.symm z.2
  have raw:Computes keyFile (fun z=>(c z).file):=(copy keyFile).computes.first
  let loc:=split_file keyFile (fun z=>(c z).vis) (fun _=>4) (fun z=>z.2.val)
    (fun z=>(c z).db.tests_pos) (fun _=>by exact Nat.zero_lt_succ 3)
    (amount _ c raw) (const _ 4) (copy keyFile).computes.second
  have pr (z:KeyIndex):split (c z).vis 4 (c z).db.tests_pos (Nat.zero_lt_succ 3) z.2.val=pos z:=
    split_fin z.2 _ _
  have e:N keyFile (fun z=>(pos z).1.val):=loc.1.congr (fun z=>congrArg (fun p=>tally p.1.val) (pr z))
  have d:N keyFile (fun z=>(pos z).2.val):=loc.2.congr (fun z=>congrArg (fun p=>tally p.2.val) (pr z))
  apply (key_field _ c raw _ e _ d).congr;intro z
  have read_:=Source.keyAt_eq (c z).toSource ((c z).codes.symm (pos z).1) (pos z).2
  rw [Equiv.apply_symm_apply] at read_
  exact congrArg tally read_

abbrev ValueIndex:=Σc:Input,Fin (c.vis*c.words^4)
def valFile (z:ValueIndex):Word:=pair z.1.file (tally z.2.val)
theorem val_row:N valFile (fun z=>z.1.db.valuesAt z.2):=by
  let c:=fun z:ValueIndex=>z.1
  let pos:=fun z:ValueIndex=>finProdFinEquiv.symm z.2
  have raw:Computes valFile (fun z=>(c z).file):=(copy valFile).computes.first
  have w:=words_ _ c raw
  let loc:=split_file valFile (fun z=>(c z).vis) (fun z=>(c z).words^4) (fun z=>z.2.val)
    (fun z=>(c z).db.tests_pos) (fun z=>Nat.pow_pos (c z).db.positive)
    (amount _ c raw) (timesPower 4 w) (copy valFile).computes.second
  have pr (z:ValueIndex):split (c z).vis ((c z).words^4) (c z).db.tests_pos (Nat.pow_pos (c z).db.positive) z.2.val=pos z:=
    split_fin z.2 _ _
  have e:N valFile (fun z=>(pos z).1.val):=loc.1.congr (fun z=>congrArg (fun p=>tally p.1.val) (pr z))
  have d:N valFile (fun z=>(pos z).2.val):=loc.2.congr (fun z=>congrArg (fun p=>tally p.2.val) (pr z))
  let y:=fun z:ValueIndex=>(finFunctionFinEquiv.symm (pos z).2:Fin 4→Fin (c z).words)
  have digits (j:Fin 4):N valFile (fun z=>(y z j).val):=Labels.Table.digit _ _ _ j (fun z=>(c z).db.positive) w d
  apply (weight_field _ c raw _ e y digits).congr;intro z
  have read_:=Source.pay_eq (c z).toSource ((c z).codes.symm (pos z).1) (y z)
  rw [Equiv.apply_symm_apply] at read_
  exact congrArg tally read_

theorem key_bank:Computes Input.file (fun c=>c.db.keybank):=by
  let src:Computes Input.file Input.file:=(copy Input.file).computes
  have K:N Input.file (fun c=>c.V+c.F):=plus (arg _ id src 0) (arg _ id src 1)
  have count:N Input.file (fun c=>c.vis*4):=mul (amount _ id src) (const _ 4)
  have fit (c:Input) (i:Fin (c.vis*4)):c.db.keysAt i≤c.V+c.F:=
    (c.db.key (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).isLt.le
  exact tabulate Input.file (fun c=>c.V+c.F) (fun c=>c.vis*4) (fun c=>c.db.keysAt)
    (fun c=>Nat.mul_pos c.db.tests_pos (Nat.zero_lt_succ 3)) fit K count key_row

theorem value_bank:Computes Input.file (fun c=>c.db.valuebank):=by
  let src:Computes Input.file Input.file:=(copy Input.file).computes
  have W:N Input.file (fun c=>c.words):=words_ _ id src
  have count:N Input.file (fun c=>c.vis*c.words^4):=mul (amount _ id src) (timesPower 4 W)
  have fit (c:Input) (i:Fin (c.vis*c.words^4)):c.db.valuesAt i≤c.bound:=
    c.db.cost_bound (finProdFinEquiv.symm i).1 (finFunctionFinEquiv.symm (finProdFinEquiv.symm i).2)
  exact tabulate Input.file (fun c=>c.bound) (fun c=>c.vis*c.words^4) (fun c=>c.db.valuesAt)
    (fun c=>Nat.mul_pos c.db.tests_pos (Nat.pow_pos c.db.positive)) fit (cap _ id src) count val_row

theorem prepare:Computes Input.file (fun c=>c.db.file):=by
  let src:Computes Input.file Input.file:=(copy Input.file).computes
  have K:N Input.file (fun c=>c.V+c.F):=plus (arg _ id src 0) (arg _ id src 1)
  have N_:N Input.file (fun c=>c.vis):=amount _ id src
  have W:N Input.file (fun c=>c.words):=words_ _ id src
  have B:N Input.file (fun c=>c.bound):=cap _ id src
  have header:Computes Input.file (fun c=>tuple c.db.dims):=K.both (W.both (N_.both (B.both (constant _ []).computes)))
  exact header.both (key_bank.both value_bank)

theorem labels_file:Computes Input.file (fun c=>c.db.state (fun i=>some (c.db.labels i))):=
  prepare.then_ (Table.compiled.reindex (fun c:Input=>c.db))

end Input
end Paper7.MainUniform.Scope
#print axioms Paper7.MainUniform.Scope.Input.prepare
#print axioms Paper7.MainUniform.Scope.Input.labels_file
