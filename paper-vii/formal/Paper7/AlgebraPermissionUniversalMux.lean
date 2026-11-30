import Paper7.NativeBinarySelectTemplate

/-! A physical two-way binary word selector, including both flag
writers. Its selector bit resides on the same actual memory tape. -/
namespace Paper7.PermissionUniversalMux
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def flags (f d:ℕ):List Row:=[gate f f d (fun x _=>!x),gate f f (d+1) (fun x _=>x)]
def choice (a b j:ℕ):ℕ:=if j=0 then b else a
def code (w f a b d:ℕ):List Row:=flags f d++selectRows w 2 (choice a b) d (d+2)
def out (d w:ℕ):ℕ:=selectedAt (d+2) w 2

theorem flag_old (f d:ℕ) (m:ℤ→Bool) (j:ℕ) (low:j<d):rows 0 m (flags f d) j=m j:=by
  simp only [flags,rows,gate_value]
  rw [if_neg (by omega),if_neg (by omega)]

theorem flag_value (f d:ℕ) (m:ℤ→Bool) (lo:f<d) (j:ℕ) (bound:j<2):
    rows 0 m (flags f d) (d+j:ℕ)=decide (j=(m f).toNat):=by
  interval_cases j <;> simp only [flags,rows,gate_value,Nat.add_zero]
  · rw [if_neg (by omega),if_true];cases m f <;> rfl
  · rw [if_true,if_neg (by omega)];cases m f <;> rfl

theorem old (w f a b d:ℕ) (m:ℤ→Bool) (j:ℕ) (low:j<d):rows 0 m (code w f a b d) j=m j:=by
  rw [code,rows_append,select_old w 2 _ d (d+2) _ j (by omega),flag_old _ _ _ j low]

theorem value (w f a b d x y:ℕ) (m:ℤ→Bool) (hf:f<d) (ha:a+w≤d) (hb:b+w≤d)
    (ax:view m a w=BitStream.low w x []) (by_:view m b w=BitStream.low w y []):
    view (rows 0 m (code w f a b d)) (out d w) w=BitStream.low w (if m f then x else y) []:=by
  let v:=rows 0 m (flags f d)
  have fa:(m f).toNat<2:=by cases m f <;> decide
  have bound (j:ℕ) (h:j<2):choice a b j+w≤d+2:=by unfold choice;split <;> omega
  have word:view v (choice a b (m f).toNat) w=BitStream.low w (if m f then x else y) []:=by
    cases he:m f
    · exact (below_view m v d b w (flag_old f d m) hb).trans by_
    · exact (below_view m v d a w (flag_old f d m) ha).trans ax
  have eq:=select_value w 2 (choice a b) d (d+2) (m f).toNat (if m f then x else y) v bound le_rfl (flag_value f d m hf) word
  simpa only [code,rows_append,out,if_pos fa,v] using eq

def template (w f a b d:Term k):Family k:=
  let start:=d.plus (.constant 2)
  .seq (.seq (gateTemplate f f d (fun x _=>!x)) (gateTemplate f f (d.plus (.constant 1)) (fun x _=>x)))
  (.seq (zeroTemplate w start) (.seq (selectStageTemplate w b d start (.constant 0)) (selectStageTemplate w a d start (.constant 1))))

theorem generated (w f a b d:Term k) (v:Fin k→ℕ):
    (template w f a b d).rows v=code (w.eval v) (f.eval v) (a.eval v) (b.eval v) (d.eval v):=by
  rw [code,←select_range]
  simp [template,Family.rows,gateTemplate,zero_template,select_stage_template,flags,choice,Term.plus,Term.eval,Bin.eval,List.range_succ,gate]

#print axioms value
#print axioms generated
end Paper7.PermissionUniversalMux
