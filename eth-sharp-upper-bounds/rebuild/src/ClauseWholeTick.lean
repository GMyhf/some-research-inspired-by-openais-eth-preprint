import ClauseWholeModel

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpETH.Compact.NativeSupportNormalize (records)
open SharpUpper.Canonical (signed serial pair_length)
open SharpUpper.Canonical.Loop (Computes.selectEmpty computes_trajectory)

def signedRows {n : Nat} (xs : List {c : Nat // c/2<n}) :=
  serial (xs.map fun c => signed c.val)

structure WholeStep where
  n : Nat
  remaining : List {c : Nat // c/2<n}
  ts : List (Finset (Fin n))

def WholeStep.file (s : WholeStep) := pair (tally s.n) (pair (signedRows s.remaining) (records s.ts))
def WholeStep.input (s : WholeStep) := false::s.file
def WholeStep.advance (s : WholeStep) : WholeStep :=
  match s.remaining with
  | [] => s
  | c::cs => ⟨s.n,cs,s.ts.flatMap fun S => (CodedTerm.mk s.n c.val c.property S).inner.terms⟩
def WholeStep.jobInput (s : WholeStep) : List Bool :=
  match s.remaining with
  | [] => []
  | c::_ => (LiteralBatch.mk s.n c.val c.property s.ts).input
def WholeStep.jobOut (s : WholeStep) : List Bool := records s.advance.ts

private theorem whole_cons {n : Nat} (c : {c : Nat // c/2<n}) (cs : List {c : Nat // c/2<n}) :
    signedRows (c::cs) = pair (signed c.val) (signedRows cs) := by
  simp [signedRows,serial,SharpUpper.Canonical.pair,show ∀ a b, pair a b=SharpUpper.Canonical.pair a b from fun _ _=>rfl,List.append_assoc]

def WholeStep.pick (s : WholeStep) : LiteralBatch :=
  match s.remaining with
  | [] => ⟨1,0,by decide,[]⟩
  | c::_ => ⟨s.n,c.val,c.property,s.ts⟩

theorem whole_tick : Computes WholeStep.input (fun s=>s.remaining.isEmpty::s.advance.file) := by
  have base : Prints WholeStep.input WholeStep.file := dropOne (fun _=>false) WholeStep.file
  have qs : Prints WholeStep.input (fun s=>signedRows s.remaining) := base.second.first
  have ts : Prints WholeStep.input (fun s=>records s.ts) := base.second.second
  have flag : Prints WholeStep.input (fun s=>[s.remaining.isEmpty]) := by
    apply (qs.ifEmpty (constant WholeStep.input [true]) (constant WholeStep.input [false])).congr
    intro s
    cases s.remaining <;> simp [signedRows,serial,pair_length]
  let head : WholeStep → List Bool := fun s => match s.remaining with
    | [] => []
    | c::_ => signed c.val
  have split_ : Prints WholeStep.input (fun s=>pair (head s) (signedRows s.remaining.tail)) := by
    apply (qs.ifEmpty (constant WholeStep.input (pair [] [])) qs).congr
    intro s
    cases e:s.remaining with
    | nil => simp [head,e,signedRows,serial]
    | cons c cs =>
      have h : (signedRows (c::cs)).length ≠ 0 := by
        rw [whole_cons,show ∀ a b, (pair a b).length=2*a.length+1+b.length from pair_length]
        omega
      rw [if_neg h]
      simp [head,e,whole_cons]
  let picked : WholeStep → List Bool := LiteralBatch.input ∘ WholeStep.pick
  have setup : Prints WholeStep.input picked := by
    let d : LiteralBatch := ⟨1,0,by decide,[]⟩
    apply (qs.ifEmpty (constant WholeStep.input d.input)
      ((base.first.both split_.first).both ts)).congr
    intro s
    cases e:s.remaining with
    | nil => simp [e,picked,WholeStep.pick,signedRows,serial,d]
    | cons c cs =>
      have h : (signedRows (c::cs)).length ≠ 0 := by
        rw [whole_cons,show ∀ a b, (pair a b).length=2*a.length+1+b.length from pair_length]
        omega
      rw [if_neg h]
      have hp : s.pick = ⟨s.n,c.val,c.property,s.ts⟩ := by
        unfold WholeStep.pick
        rw [e]
      have hx : picked s = (LiteralBatch.mk s.n c.val c.property s.ts).input := by
        exact congrArg LiteralBatch.input hp
      rw [hx]
      simp [e,LiteralBatch.input,LiteralBatch.seed,MapState.meta,head]
  have exec : Computes picked (fun s=>s.pick.out) :=
    @Computes.reindex LiteralBatch WholeStep LiteralBatch.input LiteralBatch.out
      actual_literal_batch WholeStep.pick
  have run := @Computes.then_ WholeStep WholeStep.input picked (fun s=>s.pick.out) setup.computes exec
  have body := base.first.computes.both (split_.second.computes.both run)
  have result : Computes WholeStep.input (fun s=>s.advance.file) := by
    apply (SharpUpper.Canonical.Loop.Computes.selectEmpty qs.computes base.computes body).congr
    intro s
    cases e:s.remaining with
    | nil => simp [e,WholeStep.advance,signedRows,serial]
    | cons c cs =>
      have h : (signedRows (c::cs)).length ≠ 0 := by
        rw [whole_cons,show ∀ a b, (pair a b).length=2*a.length+1+b.length from pair_length]
        omega
      rw [if_neg h]
      have hp : s.pick = ⟨s.n,c.val,c.property,s.ts⟩ := by
        unfold WholeStep.pick
        rw [e]
      have ha : s.advance = ⟨s.n,cs,s.ts.flatMap (codedTerms s.n c.val c.property)⟩ := by
        unfold WholeStep.advance
        rw [e]
        rfl
      rw [ha, hp, batch_matches]
      rfl
  exact flag.computes.append result

#print axioms whole_tick
end SharpETH.GeneralSender.ClauseBank