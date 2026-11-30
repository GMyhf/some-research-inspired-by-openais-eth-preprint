import RawRaggedGeometry
import SignedPresence
import ConcreteWireCodec

namespace SharpETH.Fixed.PreparedBank
noncomputable section
open Paper7.NativeDfsControl.Files
open SharpETH.Fixed.Producer
open SharpUpper.Canonical (signed)

/-- Preserve empty physical equality rows: degree counts key frames of
the selected row, never scans the flattened nonempty occurrence stream. -/
theorem actual_left_degree :
    Computes (fun z : Σ a : LegalClauseBank, Fin a.allRows.length =>
      pair z.1.source (tally z.2.val)) (fun z=>tally (z.1.allRows.get z.2).length) := by
  let I := Σ a : LegalClauseBank, Fin a.allRows.length
  let s : I → Word := fun z=>pair z.1.source (tally z.2.val)
  let rows (z : I) := z.1.allRows.map serial
  let addr (z : I) : Σ xs : List Word, Fin xs.length :=
    ⟨rows z, ⟨z.2.val,by simp [rows,z.2.isLt]⟩⟩
  have bank := (copy s).first.computes.then_ (physical_all_rows.reindex (fun z : I=>z.1))
  have get_ := (bank.both (copy s).second.computes).then_ (read_serial.reindex addr)
  have chunks : Computes s (fun z=>serial (z.1.allRows.get z.2)) := by
    apply get_.congr
    intro z
    simp [addr,rows,List.get_eq_getElem]
  exact chunks.then_ (count_framed_records.reindex (fun z : I=>z.1.allRows.get z.2))

def portVariables (a : ExternalClause) : List Nat :=
  (List.range a.p.n).filter a.hasVar

def safeVariables (B : Nat) (a : ExternalClause) : List Nat :=
  portVariables a ++ List.replicate B a.p.n

def safeKeys (B : Nat) (a : ExternalClause) : List Word :=
  (safeVariables B a).map (externalKey a.p.c.val)

theorem safeKeys_length (B : Nat) (a : ExternalClause) :
    (safeKeys B a).length = a.keys.length+B := by
  simp [safeKeys,safeVariables,ExternalClause.keys,portVariables]

theorem safeKeys_serial (B : Nat) (a : ExternalClause) :
    serial (safeKeys B a) = serial a.keys ++
      serial (List.replicate B (externalKey a.p.c.val a.p.n)) := by
  simp [safeKeys,safeVariables,portVariables,ExternalClause.keys,serial_append]

/-- Concatenate branch-independent physically computed words a fixed
number of times. The bound is a compiler parameter. -/
theorem repeated {I : Type} {s w : I → Word} (p : Computes s w) (B : Nat) :
    Computes s (fun i => (List.replicate B (w i)).flatten) := by
  induction B with
  | zero => exact (constant s []).computes
  | succ n ih => simpa only [List.replicate_succ,List.flatten_cons] using p.append ih

theorem padded_key_bank (B : Nat) :
    Computes (fun a : ExternalClause=>a.p.source) (fun a=>serial (safeKeys B a)) := by
  let src := fun a : ExternalClause => a.p.source
  have own : Prints src (fun a=>tally a.p.c.val) := (copy src).second
  have n := one_external_row.reindex ExternalClause.p
  have key := (constant src [false]).computes.append (own.computes.both n)
  have framed := key.both (constant src []).computes
  have pad : Computes src (fun a=>serial (List.replicate B (externalKey a.p.c.val a.p.n))) := by
    apply (repeated framed B).congr
    intro a
    induction B with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,List.flatten_cons,List.replicate_succ]
      change pair ([false]++pair (tally a.p.c.val) (tally a.p.n)) [] ++ _ = _
      rw [ih]
      rfl
  exact (encoded_external_keys.append pad).congr (fun a=>(safeKeys_serial B a).symm)

def variableAt (B : Nat) (j : Fin B) (a : ExternalClause) : Nat :=
  (safeVariables B a).get ⟨j.val,by simp [safeVariables]; omega⟩

theorem get_safe_key (B : Nat) (j : Fin B) (a : ExternalClause) :
    (safeKeys B a).get ⟨j.val,by have h:=safeKeys_length B a; omega⟩ =
      externalKey a.p.c.val (variableAt B j a) := by
  simp [safeKeys,variableAt,List.get_eq_getElem]

theorem physical_port_variable (B : Nat) (j : Fin B) :
    Computes (fun a : ExternalClause=>a.p.source) (fun a=>tally (variableAt B j a)) := by
  let src := fun a : ExternalClause=>a.p.source
  let ix (a : ExternalClause) : Σ l : List Word, Fin l.length :=
    ⟨safeKeys B a, ⟨j.val,by have h:=safeKeys_length B a; omega⟩⟩
  have key := ((padded_key_bank B).both (constant src (tally j.val)).computes).then_
    (read_serial.reindex ix)
  have key' : Computes src (fun a=>externalKey a.p.c.val (variableAt B j a)) :=
    key.congr (get_safe_key B j)
  exact (key'.then_ (dropOne (fun _ : ExternalClause=>false)
    (fun a=>pair (tally a.p.c.val) (tally (variableAt B j a)))).computes).then_
      (snd_ (fun a : ExternalClause=>tally a.p.c.val) (fun a=>tally (variableAt B j a))).computes

def hit (B : Nat) (j : Fin B) (b : Bool) (a : ExternalClause) : Bool :=
  decide (∃ c ∈ a.p.rows.get a.p.c, SharpUpper.Canonical.signed c = pair (tally (variableAt B j a)) [b])

theorem actual_port_sign (B : Nat) (j : Fin B) (b : Bool) :
    Computes (fun a : ExternalClause=>a.p.source) (fun a=>[hit B j b a]) := by
  let src := fun a : ExternalClause=>a.p.source
  let p : ExternalClause → SignedProbe :=
    fun a=>⟨a.p,pair (tally (variableAt B j a)) [b],a.nonempty⟩
  have q := (physical_port_variable B j).both (constant src [b]).computes
  exact ((copy src).computes.both q).then_ (signed_present_flag.reindex p)

#print axioms actual_left_degree
#print axioms padded_key_bank
#print axioms physical_port_variable
#print axioms actual_port_sign
theorem variableAt_real (B : Nat) (j : Fin B) (a : ExternalClause)
    (h : j.val < (portVariables a).length) :
    variableAt B j a = (portVariables a).get ⟨j.val,h⟩ := by
  simp [variableAt,safeVariables,List.get_eq_getElem,List.getElem_append_left h]

theorem variableAt_pad (B : Nat) (j : Fin B) (a : ExternalClause)
    (h : (portVariables a).length ≤ j.val) :
    variableAt B j a = a.p.n := by
  simp [variableAt,safeVariables,List.get_eq_getElem,List.getElem_append_right h]

theorem signed_hit_iff (c v : Nat) (b : Bool) :
    SharpUpper.Canonical.signed c = pair (tally v) [b] ↔ c/2=v ∧ decide (c%2=1)=b := by
  change pair (tally (c/2)) [decide (c%2=1)] = pair (tally v) [b] ↔ _
  constructor
  · intro e
    obtain ⟨p,q⟩ := pair_tensor_injective _ _ _ _ e
    have z := congrArg List.length p
    exact ⟨by simpa only [tally,List.length_replicate] using z,
      List.cons.inj q |>.1⟩
  · rintro ⟨p,q⟩
    rw [p,q]

theorem hit_padding_false (B : Nat) (j : Fin B) (a : LegalExternalClause) (b : Bool)
    (h : (portVariables a.a).length ≤ j.val) :
    hit B j b a.a = false := by
  unfold hit
  apply decide_eq_false
  rintro ⟨c,hc,he⟩
  rw [variableAt_pad B j a.a h] at he
  have q := (signed_hit_iff c a.a.p.n b).mp he
  have r := a.valid c hc
  omega

#print axioms variableAt_real
#print axioms signed_hit_iff
#print axioms hit_padding_false

end
end SharpETH.Fixed.PreparedBank




