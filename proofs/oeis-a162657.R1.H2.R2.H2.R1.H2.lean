import OMAReductions.R_oeis_a162657_R1_H2_R2_H2_R1

/-!
# The 23 regular shifts at base 11

Credit: @cheniverse with GPT-6.3 Astra (Codex).
Use the prime power q^(b+1) and compensate for the full valuation
of its divisor sum at 11. At low valuations one total shift of 28
suffices. Higher valuations use a choice of two different shifts.

Every arithmetic certificate is checked in the kernel. The prime lookup
tables are proved from 2 by the Lucas criterion. A certificate search
and its factorization software are not part of the trusted computation.
-/

namespace A162657
open ArithmeticFunction

def Realized (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78bdd3a49ef377d09f6757d5b250831fd847fc37/reductions/oeis-a162657.R1.lean#L157-L182 (via LTS Wiki)
-- Credit: @notswizz for den_of, sum_split and not_dvd_S.
theorem den_of (m n A : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : (∑ d ∈ m.divisors, d) * n = A * m) (hc : Nat.Coprime A n) :
    (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n := by
  have e : (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)) = ((A:ℤ):ℚ) / ((n:ℤ):ℚ) := by
    have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have h' : ((∑ d ∈ m.divisors, d : ℕ) : ℚ) * n = A * m := by exact_mod_cast h
    push_cast
    rw [div_eq_div_iff hm' hn']
    push_cast at h'
    linarith
  rw [e]
  have := Rat.den_div_eq_of_coprime (a := (A:ℤ)) (b := (n:ℤ)) (by exact_mod_cast hn)
    (by simpa using hc)
  exact_mod_cast this

theorem sum_split (p k : ℕ) :
    ∑ i ∈ Finset.range (k+1), p^i = 1 + p * ∑ i ∈ Finset.range k, p^i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

theorem not_dvd_S (p k : ℕ) (hp : p.Prime) : ¬ p ∣ ∑ i ∈ Finset.range (k+1), p^i := by
  rw [sum_split]
  intro h
  have : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p _)).mp h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

end A162657

/-!
# Canceling auxiliary factors in A162657

A multiplier Z supplied by the divisor sum of q^b can be used uniformly
for all exponents a, b where p divides that sum. The construction can
also draw factors from the adjusted p-part, subject to the same check.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
The starting valuation test was also described in @Value-DD's note #447619.
-/

namespace A162657
open Finset ArithmeticFunction

theorem geom_block (q x y : ℕ) :
    ∑ i ∈ range (x+y), q^i =
      (∑ i ∈ range x, q^i) + q^x * ∑ i ∈ range y, q^i := by
  rw [sum_range_add, Finset.mul_sum]
  simp only [pow_add]

theorem geom_multiple {q x y : ℕ} (h : x ∣ y) :
    (∑ i ∈ range x, q^i) ∣ ∑ i ∈ range y, q^i := by
  obtain ⟨t,rfl⟩ := h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,geom_block]
    exact dvd_add ih (dvd_mul_left _ _)

theorem period_divisor {p q d n : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hpp : p ∣ (q^d-1)/(q-1))
    (hsmall : ∀ j : Fin d, j.val ≠ 0 → ¬p ∣ (q^j.val-1)/(q-1))
    (hn : p ∣ ∑ i ∈ range n, q^i) : d ∣ n := by
  have hdv : p ∣ ∑ i ∈ range d, q^i := by rw [Nat.geomSum_eq hq.two_le]; exact hpp
  have hv := hdv.trans (geom_multiple (dvd_mul_right d (n/d)))
  apply Nat.dvd_of_mod_eq_zero
  by_contra he
  apply hsmall ⟨n%d,Nat.mod_lt _ hd⟩ he
  change p ∣ (q^(n%d)-1)/(q-1)
  rw [← Nat.geomSum_eq hq.two_le]
  have hsum : p ∣ ∑ i ∈ range (n%d+d*(n/d)), q^i := by rw [Nat.mod_add_div]; exact hn
  rw [geom_block] at hsum
  exact (Nat.dvd_add_left (hv.mul_left _)).mp hsum

/-- The numerator may pay for Z from either prime or from the other factors of Z. -/
theorem pay_aux {p q a b t Z u : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hz : 0 < Z) (cz : Nat.Coprime (p*q) Z)
    (he : (∑ i ∈ range (b+1), q^i) * sigma 1 Z = p^t*u)
    (hu : Nat.Coprime (p*q) u)
    (hnew : ¬ q ∣ ∑ i ∈ range (a+t+1), p^i)
    (paid : Z ∣ (∑ i ∈ range (a+t+1), p^i) * u) : Realized (p^a*q^b) := by
  let m := p^(a+t)*q^b*Z
  have hc := Nat.coprime_mul_iff_left.mp cz
  have cp := Nat.coprime_pow_primes (a+t) b hp hq hne
  have cr := (hc.1.pow_left (a+t)).mul_left (hc.2.pow_left b)
  have cs := (hp.coprime_iff_not_dvd.mpr (not_dvd_S p (a+t) hp)).mul_left
    (hq.coprime_iff_not_dvd.mpr hnew)
  have unit := cs.mul_right hu
  obtain ⟨z,hz'⟩ := paid
  rw [hz'] at unit
  have hz1 := Nat.coprime_mul_iff_left.mp (unit.of_dvd_right (dvd_mul_left z Z))
  have hm := Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos (a+t)) (pow_pos hq.pos b)) hz
  refine ⟨m,hm,den_of m _ z hm (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)) ?_
    ((hz1.1.pow_left a).mul_left (hz1.2.pow_left b)).symm⟩
  unfold m
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime cr,
    isMultiplicative_sigma.map_mul_of_coprime cp, sigma_one_apply_prime_pow hp,
    sigma_one_apply_prime_pow hq, mul_assoc _ _ (sigma 1 Z), he]
  calc
    _ = ((∑ i ∈ range (a+t+1),p^i)*u) * (p^(a+t)*q^b) := by rw [pow_add]; ring
    _ = _ := by rw [hz']; ring

/-- Increasing the p-exponent by s breaks the unwanted q-divisibility. -/
theorem break_cross {p q x s : ℕ} (h : q ∣ ∑ i ∈ range (x+1), p^i)
    (hs : ¬ q ∣ (∑ i ∈ range s, p^i)) :
    ¬ q ∣ ∑ i ∈ range (x+s+1), p^i := by
  rw [show x+s+1 = s+(x+1) by omega, geom_block, Nat.dvd_add_left (h.mul_left _)]
  exact hs

theorem compensate {p q a b t v : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hv : Nat.Coprime (p*q) v) (he : (∑ i ∈ range (b+1),q^i) = p^t*v)
    (hnew : ¬ q ∣ ∑ i ∈ range (a+t+1),p^i) : Realized (p^a*q^b) := by
  apply pay_aux (Z:=1) (t:=t) hp hq hne (by decide) (Nat.coprime_one_right _) _ hv hnew
    (one_dvd _)
  rw [isMultiplicative_sigma.map_one, mul_one, he]

theorem rescue {p q a b Z s w : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hz : 0 < Z) (cz : Nat.Coprime (p*q) Z)
    (weight : sigma 1 Z = p^s*w) (cw : Nat.Coprime (p*q) w)
    (hs : ¬ q ∣ ∑ i ∈ range s,p^i)
    (paid : Z ∣ (∑ i ∈ range (b+1),q^i) * sigma 1 Z) :
    Realized (p^a*q^b) := by
  have hq0 := not_dvd_S q b hq
  have hn : (∑ i ∈ range (b+1),q^i) ≠ 0 := fun h => hq0 (h ▸ dvd_zero _)
  obtain ⟨t,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  rw [he] at hq0
  have cv := (hp.coprime_iff_not_dvd.mpr hv).mul_left
    ((hq.coprime_iff_not_dvd.mpr hq0).of_dvd_right (dvd_mul_left v (p^t)))
  by_cases h : q ∣ ∑ i ∈ range (a+t+1),p^i
  · have he' : (∑ i ∈ range (b+1), q^i) * sigma 1 Z = p^(t+s)*(v*w) := by
      rw [he,weight,pow_add]; ring
    rw [he'] at paid
    have hh := ((Nat.coprime_mul_iff_left.mp cz).1.symm.pow_right (t+s)).dvd_of_dvd_mul_left paid
    exact pay_aux (t:=t+s) hp hq hne hz cz he' (cv.mul_right cw)
      (by rw [← add_assoc a t s]; exact break_cross h hs) (hh.mul_left _)
  exact compensate hp hq hne cv he h

end A162657

namespace A162657.Quads.Pratt

def modPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e % p
  | k+1, e =>
    if e = 0 then 1 % p else
    let r := modPow p a k (e/2)
    (a^(e%2)*(r*r)) % p

theorem modPow_eq (p a k e : ℕ) : modPow p a k e = a^e % p := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [modPow]
    split_ifs with he
    · simp [he]
    dsimp only
    rw [ih]
    have h := (Nat.ModEq.refl (n:=p) (a^(e%2))).mul
      ((Nat.mod_modEq (a^(e/2)) p).mul (Nat.mod_modEq (a^(e/2)) p))
    rw [← pow_add,← pow_add,show e%2+(e/2+e/2) = e by omega] at h
    exact h

theorem cast_iff (p a e : ℕ) (hp : 1 < p) :
    (a : ZMod p)^e = 1 ↔ modPow p a 224 e = 1 := by
  rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff,modPow_eq]
  change a^e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

theorem member {q : ℕ} (hq : q.Prime) (v : List ℕ) (hv : ∀ x ∈ v, Nat.Prime x)
    (hd : q ∣ v.prod) : q ∈ v := by
  induction v with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hv _ List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun y hy => hv y (List.mem_cons_of_mem x hy)) h))

end A162657.Quads.Pratt

/-!
# Checking a large table of primes in short runs

A Lucas certificate refers to factors of p-1 by their indices in
the table. These indices must be smaller than the current one.
Each run extends the proved prefix. There is no primality oracle.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.CheckedPrimes
open Quads.Pratt

structure Test where
  w : ℕ
  refs : List ℕ

def Test.Valid (a : ℕ → ℕ) (i : ℕ) (e : Test) : Prop :=
  1 < a i ∧ a i - 1 ∣ (e.refs.map a).prod ^ 384 ∧
  modPow (a i) e.w 384 (a i - 1) = 1 ∧
  ∀ j ∈ e.refs, j < i ∧ modPow (a i) e.w 384 ((a i - 1) / a j) ≠ 1

instance (a : ℕ → ℕ) (i : ℕ) (e : Test) : Decidable (e.Valid a i) := by
  unfold Test.Valid; infer_instance

def Prefix (a : ℕ → ℕ) (n : ℕ) : Prop := ∀ i < n, (a i).Prime

theorem lift_one {a : ℕ → ℕ} {i : ℕ} {e : Test}
    (prev : Prefix a i) (h : e.Valid a i) : Prefix a (i+1) := by
  intro j hj
  by_cases eq : j = i
  swap
  · exact prev j (by omega)
  subst j
  obtain ⟨hp,hd,hw,hv⟩ := h
  have cast (n : ℕ) : (e.w : ZMod (a i))^n = 1 ↔ modPow (a i) e.w 384 n = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod (a i)),ZMod.natCast_eq_natCast_iff,modPow_eq]
    change e.w^n % a i = 1 % a i ↔ _
    rw [Nat.mod_eq_of_lt hp]
  apply lucas_primality (a i) e.w ((cast _).mpr hw)
  intro r hr dr he
  have pr : ∀ p ∈ e.refs.map a, Nat.Prime p := by
    intro p h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact prev t (hv _ ht).1
  have hm := member hr _ pr (hr.dvd_of_dvd_pow (dr.trans hd))
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  exact (hv t ht).2 ((cast _).mp he)

def run (a : ℕ → ℕ) : ℕ → List Test → Bool
  | _, [] => true
  | i, e::es => decide (e.Valid a i) && run a (i+1) es

theorem extend_run {a : ℕ → ℕ} {k : ℕ} (prev : Prefix a k)
    (v : List Test) (ok : run a k v = true) : Prefix a (k+v.length) := by
  induction v generalizing k with
  | nil => exact prev
  | cons e v ih =>
    rw [run,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.length_cons,show k+(v.length+1) = k+1+v.length by omega]
    exact ih (lift_one prev ok.1) ok.2

end A162657.CheckedPrimes

namespace A162657
open Finset ArithmeticFunction

theorem geom_congr_one {r N : ℕ} (hr : r ≡ 1 [MOD N]) (k : ℕ) :
    (∑ i ∈ range k, r^i) ≡ k [MOD N] := by
  have e : (∑ i ∈ range k, r^i) ≡ (∑ i ∈ range k, (1:ℕ)^i) [MOD N] :=
    Nat.ModEq.sum (fun i _ => hr.pow i)
  simpa using e

theorem geom_product (x a b : ℕ) :
    ∑ i ∈ range (a*b), x^i = (∑ i ∈ range b, (x^a)^i) * ∑ i ∈ range a, x^i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, geom_block, ih, sum_range_succ, add_mul, pow_mul]

end A162657

/-!
# Simultaneous shifts at two target primes

The trial exponents are a+s+t and b+1. An auxiliary integer Z is
paid for by the two geometric sums. The variable t is the full
11-adic valuation of the sum at q. The integer s is fixed by Z.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven
open Finset ArithmeticFunction Quads.Pratt

/-- A modular test for divisibility by a factor of a very long sum. -/
def hit (r W q k : ℕ) : Prop :=
  modPow ((q-1)*r) q 96 k * W ≡ W [MOD (q-1)*r]

instance (r W q k : ℕ) : Decidable (hit r W q k) := by unfold hit; infer_instance

theorem hit_iff {r W q k : ℕ} (hq : q.Prime) :
    hit r W q k ↔ r ∣ (∑ i ∈ range k,q^i)*W := by
  have h : q^k*W = W + (q-1)*((∑ i ∈ range k,q^i)*W) := by
    rw [← mul_assoc,mul_comm (q-1),geom_sum_mul_of_one_le hq.pos,← one_add_mul,
      Nat.add_sub_of_le (Nat.one_le_pow _ _ hq.pos)]
  have e := (Nat.mod_modEq (q^k) ((q-1)*r)).mul_right W
  rw [h] at e
  unfold hit
  rw [modPow_eq]
  constructor
  · intro d
    have hh := e.symm.trans d
    rw [← Nat.modEq_zero_iff_dvd]
    apply Nat.ModEq.mul_left_cancel' (Nat.sub_ne_zero_of_lt hq.one_lt)
    rw [mul_zero]
    exact Nat.ModEq.add_left_cancel' W (by rw [add_zero]; exact hh)
  · intro d
    have hh := (Nat.modEq_zero_iff_dvd.mpr d).mul_left' (q-1)
    apply e.trans
    simpa only [mul_zero,add_zero] using hh.add_left W

/-- The quotient of the long sum by its first block is a q-unit. -/
theorem extra_unit {p q a g : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hg : g ∣ a+1) (ok : (¬q ∣ ∑ i ∈ range (a+1),p^i) ∨
      (q ∣ (∑ i ∈ range g,p^i) ∧ ¬q ∣ a+1)) :
    ∃ V, (∑ i ∈ range (a+1),p^i) = V*(∑ i ∈ range g,p^i) ∧ Nat.Coprime (p*q) V := by
  obtain ⟨k,hk⟩ := hg
  let V := ∑ i ∈ range k,(p^g)^i
  have eq : (∑ i ∈ range (a+1),p^i) = V*(∑ i ∈ range g,p^i) := by
    rw [hk,geom_product]
  have dv : V ∣ (∑ i ∈ range (a+1),p^i) := by rw [eq]; exact dvd_mul_right _ _
  refine ⟨V,eq,((hp.coprime_iff_not_dvd.mpr (not_dvd_S p a hp)).of_dvd_right dv).mul_left
    (hq.coprime_iff_not_dvd.mpr ?_)⟩
  intro h
  rcases ok with hu|⟨hs,hn⟩
  · exact hu (h.trans dv)
  have hc : p^g ≡ 1 [MOD q] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos),← geom_sum_mul_of_one_le hp.pos]
    exact hs.mul_right _
  have di := ((geom_congr_one hc k).dvd_iff (dvd_refl q)).mp h
  rw [hk] at hn
  exact hn (di.mul_left g)

/-- The b+2 sum has t copies of 11 and no factor q. -/
def AtLevel (q y t : ℕ) : Prop :=
  ∃ u, (∑ i ∈ range y,q^i) = 11^t*u ∧ Nat.Coprime (11*q) u

theorem exists_level {q : ℕ} (b : ℕ) (hq : q.Prime) : ∃ t, AtLevel q (b+2) t := by
  have hq₀ := not_dvd_S q (b+1) hq
  have hn : (∑ i ∈ range (b+2),q^i) ≠ 0 := fun h => hq₀ (h ▸ dvd_zero _)
  obtain ⟨t,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 11 (by decide)
  rw [he] at hq₀
  exact ⟨t,u,he,((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr hu).mul_left
    ((hq.coprime_iff_not_dvd.mpr hq₀).of_dvd_right (dvd_mul_left u _))⟩

/-- The 11-adic valuation at the start of a block. -/
def Count (q k t : ℕ) : Prop :=
  hit (11^t) 1 q k ∧ ¬hit (11^(t+1)) 1 q k

instance (q k t : ℕ) : Decidable (Count q k t) := by unfold Count; infer_instance

theorem level_of_count {q k b t : ℕ} (hq : q.Prime) (cnt : Count q k t)
    (hd : k ∣ b+2) (unit : ¬11 ∣ ∑ i ∈ range ((b+2)/k),(q^k)^i) :
    AtLevel q (b+2) t := by
  have hp : Nat.Prime 11 := by decide
  unfold Count at cnt
  rw [hit_iff hq,hit_iff hq,mul_one] at cnt
  obtain ⟨⟨w,hw⟩,hn⟩ := cnt
  have cn : Nat.Coprime 11 w := hp.coprime_iff_not_dvd.mpr (by
    intro h
    rw [hw,pow_succ] at hn
    exact hn (mul_dvd_mul (dvd_refl _) h))
  let V := ∑ i ∈ range ((b+2)/k),(q^k)^i
  have eq : (∑ i ∈ range (b+2),q^i) = 11^t*(V*w) := by
    calc
      _ = V*(∑ i ∈ range k,q^i) := by
        unfold V
        rw [← geom_product,Nat.mul_div_cancel' hd]
      _ = _ := by rw [hw]; ring
  refine ⟨V*w,eq,((hp.coprime_iff_not_dvd.mpr unit).mul_right cn).mul_left ?_⟩
  apply (hq.coprime_iff_not_dvd.mpr (not_dvd_S q (b+1) hq)).of_dvd_right
  change V*w ∣ ∑ i ∈ range (b+2),q^i
  rw [eq]
  exact dvd_mul_left _ _

theorem level_of_end {q k b t : ℕ} (hq : q.Prime) (cnt : Count q k t)
    (ht : 0 < t) (hd : k ∣ b+2) (last : ¬ k*11 ∣ b+2) :
    AtLevel q (b+2) t := by
  apply level_of_count hq cnt hd
  have h := (hit_iff hq).mp cnt.1
  rw [mul_one] at h
  have hc : q^k ≡ 1 [MOD 11] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos),← geom_sum_mul_of_one_le hq.pos]
    exact ((dvd_pow_self _ ht.ne').trans h).mul_right _
  intro hh
  have dvd := ((geom_congr_one hc ((b+2)/k)).dvd_iff (dvd_refl 11)).mp hh
  exact last ((mul_dvd_mul (dvd_refl k) dvd).trans (dvd_of_eq (Nat.mul_div_cancel' hd)))

theorem no_early {r p k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (div : p ∣ (r^k-1)/(r-1))
    (first : ∀ i : Fin k, i.val ≠ 0 → ¬p ∣ (r^i.val-1)/(r-1))
    (n : ℕ) (hn : ¬k ∣ n) : ¬p ∣ ∑ i ∈ range n,r^i := by
  intro hs
  have hd : n%k ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  apply first ⟨n%k,Nat.mod_lt _ hk⟩ hd
  change p ∣ (r^(n%k)-1)/(r-1)
  rw [← Nat.geomSum_eq hr]
  rw [← Nat.geomSum_eq hr] at div
  have hx := div.trans (geom_multiple (dvd_mul_right k (n/k)))
  have whole : p ∣ ∑ i ∈ range (n%k+k*(n/k)),r^i := by rw [Nat.mod_add_div]; exact hs
  rw [geom_block] at whole
  exact (Nat.dvd_add_left (hx.mul_left _)).mp whole

/-- A certified multiplier contributes one q and s copies of 11.
It is usable for every length divisible by k on the q side. -/
def Offer (q k g s : ℕ) : Prop :=
  ∃ Z w : ℕ, 0 < Z ∧ Nat.Coprime (11*q) Z ∧
    (∑ i ∈ range g,(11:ℕ)^i)*sigma 1 Z = 11^s*q*w ∧
    Nat.Coprime (11*q) w ∧
    Z ∣ (∑ i ∈ range k,q^i)*((∑ i ∈ range g,(11:ℕ)^i)*sigma 1 Z)

theorem use_offer {q k g s a b t : ℕ} (hq : q.Prime) (hne : 11 ≠ q)
    (offer : Offer q k g s) (atY : AtLevel q (b+2) t) (hk : k ∣ b+2)
    (hg : g ∣ a+(s+t)+1)
    (ok : (¬q ∣ ∑ i ∈ range (a+(s+t)+1),(11:ℕ)^i) ∨
      (q ∣ (∑ i ∈ range g,(11:ℕ)^i) ∧ ¬q ∣ a+(s+t)+1)) :
    Realized (11^a*q^b) := by
  have hp : Nat.Prime 11 := by decide
  obtain ⟨Z,w,hz,cz,hw,cw,paid⟩ := offer
  obtain ⟨u,hu,cu⟩ := atY
  obtain ⟨V,hV,cV⟩ := extra_unit hp hq hg ok
  let X := a+(s+t)
  let m := 11^X*q^(b+1)*Z
  have hm : 0 < m := mul_pos (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hz
  obtain ⟨cp,cq⟩ := Nat.coprime_mul_iff_left.mp cz
  have cc := (cp.pow_left X).mul_left (cq.pow_left (b+1))
  have eq : sigma 1 m = (11^(s+t)*q)*(V*u*w) := by
    unfold m X
    rw [isMultiplicative_sigma.map_mul_of_coprime cc,
      isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_pow_primes _ _ hp hq hne),
      sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hq,hV,hu,pow_add]
    calc
      _ = V*(11^t*u)*((∑ i ∈ range g,(11:ℕ)^i)*sigma 1 Z) := by ring
      _ = _ := by rw [hw]; ring
  have hd : Z ∣ sigma 1 m := by
    have d := paid.trans (mul_dvd_mul (geom_multiple hk) (dvd_refl _))
    rw [eq]
    rw [hu,hw] at d
    exact (d.mul_left V).trans (dvd_of_eq (by rw [pow_add]; ring))
  rw [eq] at hd
  obtain ⟨r,er⟩ := ((cp.symm.pow_right (s+t)).mul_right cq.symm).dvd_of_dvd_mul_left hd
  have cr := ((cV.mul_right cu).mul_right cw).of_dvd_right (show r ∣ V*u*w by
    rw [er]; exact dvd_mul_left _ _)
  obtain ⟨c1,c2⟩ := Nat.coprime_mul_iff_left.mp cr
  refine ⟨m,hm,den_of m _ r hm (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) ?_
    ((c1.pow_left a).mul_left (c2.pow_left b)).symm⟩
  rw [← sigma_one_apply,eq,er]
  unfold m X
  rw [pow_add 11 a,pow_succ q b]
  ring

/-- Two shifts that are incongruent modulo the order cannot both fail. -/
theorem use_either {q k s d a b : ℕ} (hq : q.Prime) (hne : 11 ≠ q)
    (lo : Offer q k 1 s) (hi : Offer q k 1 (s+d))
    (sep : ¬q ∣ ∑ i ∈ range d,(11:ℕ)^i) (hk : k ∣ b+2) :
    Realized (11^a*q^b) := by
  obtain ⟨t,ht⟩ := exists_level b hq
  by_cases cl : q ∣ ∑ i ∈ range (a+(s+t)+1),(11:ℕ)^i
  · apply use_offer hq hne hi ht hk (one_dvd _)
    left
    rw [show a+(s+d+t)+1 = (a+(s+t))+d+1 by omega]
    exact break_cross cl sep
  exact use_offer hq hne lo ht hk (one_dvd _) (.inl cl)

end A162657.Eleven

/-!
# A table of auxiliary primes verified by Lucas tests

The search tree stores blocks of 24 integers. Each proof below certifies
a new interval of indices using only the already verified prefix.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.JointPrimes
open A162657.CheckedPrimes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private def block (j : ℕ) : ℕ × ℕ :=
  if j < 43 then
    if j < 21 then
      if j < 10 then
        if j < 5 then
          if j < 2 then
            if j < 1 then
              (7,0xb34e7c98f0debb6abd5a94a7ce97264468b0e14182)
            else
              (8,0xdfd3c7c5c1bfb5b3ada7a39d97958b89837f716d6b676561)
          else
            if j < 3 then
              (9,0xb3d86bb5ba8d2e7b399bcce4b1b8cc561f0d83c05f6f177ba5cae3)
            else
              if j < 4 then
                (9,0xfbfcfd7e7eff4f9fcde4f0777b7d8ebf4ba3cce471b85bfdeeeb6f)
              else
                (10,0xa4e8da1e83a06779ae699965f966579464b9063b8e6338b6238760b825fd)
        else
          if j < 7 then
            if j < 6 then
              (10,0xcef37cd72bca71dc4f05c06f9bd6efb9ee3b76d7b3ec5af6b3aaea5a8695)
            else
              (10,0xf97dff5fd1f2fc7ee7b3eb7a9e8797e3f8bddf73dc76dd7f5bd6755d1f3d)
          else
            if j < 8 then
              (11,0x9172063fc698c71762ac4f89311621c3f85b09e12c1b83303e04c077fafedfabf1)
            else
              if j < 9 then
                (11,0xaa34be94d17a2b44685d09a073fe7eceb9c335667ccd98f3065ecb195328e4ec93)
              else
                (11,0xc5788f0fe17c1b81efddf3bcf76eeadcbb7f6ced6dabb3f666cad93b1f596aed57)
      else
        if j < 15 then
          if j < 12 then
            if j < 11 then
              (11,0xe3fc4f84efddf7bdf78ed3d9bb175deadd47a874ee85cff94f26e49c8f9071ee2f)
            else
              (12,0x82782181580f8057ed7eb7e17d37cf7c97c37bb79f78d78b77376d76175575174f745727)
          else
            if j < 13 then
              (12,0x95995594994393592591d9079058f58e98e18db8cb8c38bf8ad89f883871859853841833)
            else
              if j < 14 then
                (12,0xaabaa9a9fa97a93a8ba75a67a61a57a3da21a1fa139fd9f79eb9e39d99a399b98998596b)
              else
                (12,0xc2fc25c11c0bbfbbe9bddbb9bb7b9bb89b7bb6fb65b51b3fb2db15af3af1aedacfac1ab5)
        else
          if j < 18 then
            if j < 16 then
              (12,0xdc7dbdda3d8dd8bd81d4fd3fd3dd21d1fd03d01cfbce5ce3cb9cb5cb3c91c83c61c5bc31)
            else
              if j < 17 then
                (12,0xf07eeded5ec3eb7eb1e9be87e75e71e57e4be3be35e2fe27e21e1de09dffdf3dd3dcddc9)
              else
                (13,0x896c4562170e7857c296123087842c1e60a303f80fc00dffafbb7dabeb5e62f29792bc5de1af0b)
          else
            if j < 19 then
              (13,0x9a7cd2668730d96fcb364fb253918c8ae44720d8fac7be3cf1d78e8c69e33718d8c1c5be2bf147)
            else
              if j < 20 then
                (13,0xa95d496a3f517a82d39e9c74bda50d27e91b46fa35d16687742fa10cfe67db3d59cecdee6d3357)
              else
                (13,0xbffdfcefab7bfbdcde96f2b70fb72db66d9f6c3b54d86ec1f5f7ae2d706b37597ac8d63ead7567)
    else
      if j < 32 then
        if j < 26 then
          if j < 23 then
            if j < 22 then
              (13,0xd10e84740ba03cd8e65f2f395bca8e517267931c75e3671a389dc42e1ff0fb867c26e0ef06f835)
            else
              (13,0xe8df3cf94bc33e15f0677dfb9ddc8edff6e7b4fda3ed0764baffd67ea9f4fba7bd34e8ff46ba2f)
          else
            if j < 24 then
              (14,0x817e04780ce0117e95f997dedf757d2df1b7c3defd7b2dec579c5e2f785de137625d7b75c5d637505d35)
            else
              if j < 25 then
                (14,0x8cd63338ca6285899e24b889620987961dd875e1c787061b3865e18585ce15b84d610d83fe0ed81f6077)
              else
                (14,0x9b766c39a3e681996665398fe62797e65bd963654394664f793d64dd935e4cd92ee45f8f1638f8dae359)
        else
          if j < 29 then
            if j < 27 then
              (14,0xadeeb6dad56b4fab76acdaae6a8baa26a5fa87699ba57693fa3de8d5a2f6851a0fe83da07e813a01e74d)
            else
              if j < 28 then
                (14,0xc5ff14bc50f139c49f0fdc3ef0bfc257071c19f055c0deff9bd16ed3b87ee07b77ed61b0d6c2fafcebeb)
              else
                (14,0xdabf623d6ff5a1d63f517d3874c9d22f481d18f41bcff73a1ce0f335cbcf29fc9ef1d5c70f1a9c67f199)
          else
            if j < 30 then
              (14,0xf217c65ee7fb71ed67b03eb37aa5e99fa5be92f9ebe73798be60f91de33f899e197857e1077c9dc076e3)
            else
              if j < 31 then
                (15,0x88a7112e214c3c7875f0e36148c2738447081e0dec1598277048607bc0eb7f9afb0df50be657c3af5cde7bbc97)
              else
                (15,0x9f4b3c6677dceb59d5f3a866fccd1b99c3303e543ca8194fb26ae4b1c86b90ab1a0633cc5c78a23141625fc465)
      else
        if j < 37 then
          if j < 34 then
            if j < 33 then
              (15,0xb5fb6a56c8dd7e5ae0f59d6acbd51ba98b5156a1bd413a81b4fce9cfd315a44f486e8bcd149a193428681fcfd9)
            else
              (15,0xd457a59748be901d08b97172dce557ca7f936f1a1e2d7c55b8876ffddf7bbe77786ef06ddc1b8eb6f26dc3db49)
          else
            if j < 35 then
              (15,0xf1bbe0f7af5f58bea4bd387a6ef489e71bcd6f971f243e073c09f7e9efcddec3bcf777dee03daffb53f63eea37)
            else
              if j < 36 then
                (16,0x91f38fe18f158d018c8f8b098af18a19892d8893872f86cf8447844183b18353832182f982438233815f7d3b7d1d7bd3)
              else
                (16,0xa2bba291a279a141a0f3a0bda0619e2d9cbb9c119b2f9b279a1b9941986b9635961f95359521943f93dd939792999203)
        else
          if j < 40 then
            if j < 38 then
              (16,0xb567b21fb107affdaf9fae05adf3ad5fad53acf1acebacd9ac37a9eba987a8a9a793a651a603a3e5a379a32ba321a2c5)
            else
              if j < 39 then
                (16,0xdb11da5fd9a9d8a1d70bd321d0bdd033cef5ce93ce0bca8dc685c4f1c365c119c101bff3becfbe5bbe09bb27ba29b713)
              else
                (17,0x8321c18c60aff039f80dfbffbdfc12fe037c05bd725e826f37377f0bbf15dcf6eadf755dba4b5d21ee86973e2b9addc82edc6f)
          else
            if j < 41 then
              (17,0x93ddc9ab64c57240790f0c83a63c571a738b82c5b9e2c0714b98895c3dee1ee70efb873fc381e1bff0d8986c0c2b5e12eb08d9)
            else
              if j < 42 then
                (17,0xad52d5deea9b35451a979d4546a1fb47d1a290cfc0e7b7f3d479d56ce3be703f37f59bf0cd89e6a57316f96e7cb1ae53bb28d5)
              else
                (17,0xdb96ed88f67d3b1b7d4c7e9e174d27a1a9ce82e5d672a2790a3c83de408719378c2bbe73df2deef8f7185b3b4d90fec7175f3d)
  else
    if j < 64 then
      if j < 53 then
        if j < 48 then
          if j < 45 then
            if j < 44 then
              (18,0x846c60c638242e050f805c5fe5b7ee85f7db7cb05eb23788e5df8977b9dd9e975dc5d539750f5cfdf73b1dce61737cdcbd96f675ba13)
            else
              (18,0xa098678b39d31e746d9bfa66e7599e0e662d994ae60ad97bae5b479546652118f15e399b8d44e33fb8c6fe30d18b73e206186ffe15ad)
          else
            if j < 46 then
              (18,0xbd2feda09b58f6d5ddb4caed16fb332ecbcfb2366b9a5ae4c6b871ad83eb3c3ac996af19aad16a4eda892e9c47a61fe97bfa5a1e90d7)
            else
              if j < 47 then
                (18,0xe9737a547e60478bf7e263f8053dee6f7913dd8df6f89db11f3c3dce6a734b5cbce725dbc8d4f1f13c589711f3c410f047fc0d06fc5d)
              else
                (19,0x89bd709f6e1344c123180ebf01c1602dcc02e3801eeffe85fe3cbfba77f276fdd0df48bbe8817a06ef3c1de710bc51b77e22eee7dd88fba60f)
        else
          if j < 50 then
            if j < 49 then
              (19,0xa917f4bce6947bd2541a278f420067ceace7099c19736cce6489ca99b94fb324ace48afc8c079041f201fe3d29c76d18e41319b4e2dcfc4ea9)
            else
              (19,0xc79e38e2f71b7be326bc631b8884f0f5ae0f11c1ca36ef46d32ad9e73b1fc3638bec498d873fb0d3f5ab5eb54dd6569ac32b5622ea82bd4c19)
          else
            if j < 51 then
              (20,0x819198166b80e097fddd7f74d7f2d17e8417e83f7c9f979add78aab78671772557621d74a8f7462f6ee436df57671936641565ee565e61657a364085)
            else
              if j < 52 then
                (20,0x9e07d9c52f9baa19adc395b6d9358392edb925b7900fd8f98d8f8798e6c78e4f38d6d18ce278bc038bb018a3b9846c183e5b82ff382763821d582051)
              else
                (20,0xcbce3cab47c7e95c3d49c0439bf6bdbf287bbd27ba9a1b808bb782db6825b54dbb4d49b31f7b2d7db18d1b087fad5e7ab785a90a5a34299fe539ea37)
      else
        if j < 58 then
          if j < 55 then
            if j < 54 then
              (20,0xffd33fa4b3f3c1df2d3df1555ef249ed8c9ed06debea3ea197e9bf9e32b1e13c1dfa5ddde99da55dda12bd9c57d926dd5cbfd53fdd28bfd1c7bcd95d)
            else
              (21,0xb244cd873eeb56b759065aabadd495b6a3a7350901a2831cdb3366c703321ab96c9fcb64c64a3fb214719033fc7af663346b176fd8b677c219b61015306529)
          else
            if j < 56 then
              (21,0xd9c56ebef9f5bb03aacddd3c28e9c9bf3807b99c55c8637e3f2bf1f45b8f95bc683fe31def1776b89583c47e2e0cf0705b8381153ba561dc045ecae4b64e25)
            else
              if j < 57 then
                (22,0xa4e9ae6489992c4f6428e18b6776228c58864e6187dd82ff3601d0f804d0dff10b7ee865fa4d17e1b95f468379fd5de5f8f7969e5d432f716495c524570a415b857f)
              else
                (22,0xd353af37307cb79072d1a9c8280719b71c2a81700b95bfca96fc935bf1246dadb7b58cc6d2d97b31b0ec8c27b1805ec3be7b0e7d6bb9fdac787eade13aaaaae96b09)
        else
          if j < 61 then
            if j < 59 then
              (23,0x9a88433344ae662d0cc974798ceb330328e5f7a0ca0ee792e11323c6de2fce3c3c5718206d2ff2d7decfc5bc51af77be9aeca1b5d6b20b9529370a416de6375b1b5cb568a9)
            else
              if j < 60 then
                (23,0xd5733baa7f9f405d5e7f505cf595b9cfedf256aae37e79c4119f860f370b8a1e0737fb57efb5e9f56bb588d63c3fab65ff51da1e991f8d28a93a4a12f45da2e8b746ce8f87)
              else
                (24,0x9ed1e59eae9b9c6eff9a658b94d55d92c4f59230118befc18a4ced87a36982fef77f1eed7eaf577d49837b3f177b363b76e58375ebb57583a174f39973ffe77315036f8b856f43fd)
          else
            if j < 62 then
              (24,0xdd4b33d01801cf9299cf1861ce7181cd9699ccf49fc84df7c58dabc3947bc36931c2e285c0ae5bbefda1bc4a13b65199b5fbe5aecb0fa8b1a9a76dada4b74da3f9e5a3701da24109)
            else
              if j < 63 then
                (25,0xa772e5d2ed7b68aae13432907a0e8a3cbd036e4b11cb239e3f918b7ec76a876343ed30d46f584df2ec0e946de62452f1c98b784df3bb1f9ddd60e82ea92fb749e25b98a815bf343ade6373)
              else
                (25,0xe5d975f13ad3f7c683fbaa92ddbabaaebef9c755cceba79d4fc506ede1d515f0b0b2f822c15bde9f4dc38cfede6b536b1987b3b349d89d5febf84c75aa8bdac993ad629dbea3f0c351dc9f)
    else
      if j < 75 then
        if j < 69 then
          if j < 66 then
            if j < 65 then
              (26,0xab4417eaaf1f3a8d88b6a2d377a75fd0e83a28d96fc7fe5b5a65967cd8659578d9310066435f898da32ae207cef8780aa614765d810f58601851b7cdd1e5ef3f7377de2c5d70d0374a36a5cda23f)
            else
              (27,0x97246772ddc71e4b329ac815c2b8bc81530e29dd6096eefbf9fab17c6bf16f8bc2edea2c0bbb2f5f573aad46d3d20c5a6869db3c273d650e20ac01cded7b7f0faf1f1d95b645deb5fdb55688355ac3be61)
          else
            if j < 67 then
              (28,0x889767b86c67737fcb2ef7f296f57d43e537d06ac17bdf7f9798914976e3697701c6a16ee754b6ed96c16d6feeb658450963f89895f21d835b28cc95877cc153eeb655386c9351fcba7513c71f504c0eb4d0aa1f)
            else
              if j < 68 then
                (28,0xf3c967ff03c919ef2af21e650471e29f475e27abf9e157b5de038d41dc98095db48197ba80b07b53554db0863dfac8e43ba3f974da3881c19ef95379ea9a7f9e848279d6629193130e18d874b18d25a358aaee8d)
              else
                (29,0xf312291f46f15cf9d19903ca17361e0f2bd8ed63bc7761052039525a47c517ccbe13e2046f660ec7705c781a91380dd45a6ee695dc6ab3ce4f619587dfcc8e78fbe3c99e2b1c3f1958d25a34c2c2c6a6084d97af4437d3)
        else
          if j < 72 then
            if j < 70 then
              (30,0xc6e1795714569abbd983b1ef374655bbd73fd6e64ec2db5289556c1b77d3b0193bbebb26d2b9ca42e9670ea9eb984678d65d2c3cf94ec661e524ed3993a464de4d61ef391c2256e2a1bad38871969601cc4757ee50dedea9d6e7)
            else
              if j < 71 then
                (31,0xb06ddf4f5f384b268177f83cfc459279e727b0732a4911e5c73fb5ca76330d8c35fa9317f2df1e23df6ccc2c8fa177f51ecfef6565f7dd0aed8ab89eafe37064a886daa68e85a7a4a53b3f6769f67235adacdf0750d99ebeafb248b303)
              else
                (32,0xce46b5b5cc6db611c712dcdbc6e3aae7c17decadc0683f41b9a9539bb889da2fa8ebc0c9a81ef2839952488d9800b77796fc7b3b9587dfc78d96b633856baeef83698bd380ab2d1773ea4cef6df6ec836ce41b1365a452095d46918759370ce3)
          else
            if j < 73 then
              (33,0xa9fbcfa1d4fc440fe99508b3f4449a47397bd8f29c793a0726322db4af147f715f89e52c0fc4a95b1d61a5217470569b90f7e9bc363be4a43525e237211af108f00d765b3b43b6c0a06b5b359af62d77d760b6aa664aeb54bd4beda663e07ed2fa6499)
            else
              if j < 74 then
                (34,0xc1897e62ef51af44fb128dd886b44b46f5abb1933eea25bf323a292b77466748709d8e6099bd633799a4f89214a775ffa9bd5f7e9fc9455f8088ba17c13669e5dedb80ef7011f065d9c8d6b6b63599ae6d8aa174876254404cd7868419f5b885d6bd5d4d4165)
              else
                (36,0x9af36069d9958da94f94e5bcd2992d1f0c699163f6c918f2740e47800b22e276ea6ccd735d3e096d55946e67a754a9dbf01431a088eb41bc5c6233ef155f853c93cf8ef3abd9177739d2137c3384be86fd372d4ffa7354bd4beb350a2c897347d89d55340cb57b330c823559)
      else
        if j < 80 then
          if j < 77 then
            if j < 76 then
              (37,0xf287204c1ea7ad8a506fe192b5ab7e9e074a1bc157a6e3d341aba5368a4addd133811a383598f07e168c8078d0e16159e4f70f039c3a9bf7c60068ceba3b8966edccb05364ee22bff5b7625976e55b0c823558d8183331d6b60ab9a59582d643f3abb8730add50734e8bea1bd2767b)
            else
              (40,0x9db0aea82f908c1592f3907b38d73d85cfc7227d82806bc3b17f47fb37857e2b3d747579343a614b68fb13aa9f60a85e90f159e1c507fb59adecec5f54d07fc2495304508ee949bdec559946a8c8744d41c2149cf1370eba4a75329c56b2d530042d14eb2c1c37b0a3292acf4c29274a482261201e974c43)
          else
            if j < 78 then
              (42,0xe80ba8eb9cf94b5383bfbe27356f915f7a4ab27161d66874df7b725127b8dedc54919a836ed7395e47c1b0394f1340eab590e76b7a593e2ea4be07d00e8eff7cae30d21edea0981198d6450a103bfd8172ef63bf581ca789a0549aa126f9749b7489159d23578e8ac93efc5b9c514faada71acf2d6f3d1ed54aeb29c34c5)
            else
              if j < 79 then
                (46,0x82d1b98893f5d3099c5364b7285dec3be55c7319cea1976c5efa9400ed55007b252e1475da2911654fae59560aa73e383f683914c9449ee37b52f6a74313b549d4b18cdf7526dca3d50ef4924925b6db7246af1d1591c7f25a776f231dc0d37ad99474bb4d8bd6f1a5c5e322fd46297026094718172ef63bec570d197d8cd11ab81e930943a5cc7c906f)
              else
                (50,0xae2a0906facf6619d01ed0bf18fd5c7ae4234e15dd934cbef77b94d9ff6b985ad3768711a4b487e030a03875002d69f298533719debb74464b125c1a7a4852344589b5169c6d121ea4127d1b2eda24930345be4d52ee82f143f8024eac3c41756acc9edd0fd407d9f85b437e26f0ff8c10bc3f3d92fa742edb81283a9b0aac8f14c658c29c39e6e37a30996698d5ae5c254fc713a58b)
        else
          if j < 83 then
            if j < 81 then
              (57,0x889af4c1fa54a8bd96263add135d5d508ea9f8b2a3ad17c795850e73150392a35fd274c9f523a391b26cd4ec1d397395cf0a67659bf3566d4d308d166980d3509836a3acef36684a40fcc08b1054a48487eb5141beb21fb116cb1a76590db0d666bc22ec85e42c740d84aa3d8be2ac1ac8e913bd2ec3204e4788670a51d9c0f4433137166b0ab36139ed9aea505910616f3b91fd3dc8239d11aa6ecd540d9833a49ad44204419ec88eb8ef)
            else
              if j < 82 then
                (63,0xb09c27f73f5f8adf52faaac79eadce467b41d26d35516faaf7a2a56661e14ef48a0bfc47c022e7a672c91b7d49c4384c47c0d89c5c1a09941cd874b171959521a9dc7cfee3e9da4176e5eb99483f547f725ad4f22ab3589912a8617601e5d0e209bb63e322e3a1bf327b47f1603743481ad3791622ef865225066868d1870c8d642ae1446ff21634d49b845810742864df7e5ff976f8507361d2c5c656508b2f931c5e971be0ed563d178c655240cb2403035ec9d1811b7653689c6bf5)
              else
                (72,0xbab1005585af3587edb66365ea5acee18ebb8895b733be4dd8b62784251b5c22dfa3649179646f0d673dd07de14d88e730eb88bbe4d73ff0ef72363f4c5a7734748ccc437dd66c412bb3fc8cc564f9b309216fc075834d2b27bd188be773dab38cdf350acac6356b0f7a1f170a5c8ab6c3edb5f8050622f9dcf6ace337cd041fac13b229e8b04901ef31b73f2b72e2d101df48f71bf3a42a4b01bc894a5efde5b97101672a23479740c01d0082ea27bf3912ef5100819fbda6768bac25007100eb84c5bf755b006baaa8244d55618d005f35ee5c8699683b)
          else
            if j < 84 then
              (99,0x96ea01d2d9e192f1e2140a002d2f51c84194255fdfe22ad5fc094273ad100672fa2b7c69b380a870e9fd6d9d608a1c7d43f005761eb4c04670b0024e5a620034a690b2da67b0486733e74005d7c4e5dcc6fe49dd0d466800b9bdaef4c9c98ef15a634100086dda9f3f31e1abc3b3eba0000a7db6c1f2021b1bc40adc00013acb19e3625b568b2762800019284d95154fcf43f4931000028b5d9322536b29e1ad320000224d001b9d5c9a7c9a3c4000011ac6399fce531c3290b8000018e2890ac83815f8402d000000bab1005585af3587ed2000001638f691e72e9bfc3ea4000000fb15c7145ee3f15b618000001b56872d6b79a1234eb00000024db3bf21685e4430de0000003ff0ef72363f4c5a76c0000006bc998d8e6c84056dc8000000cc850006e95babe7bb)
            else
              if j < 85 then
                (196,0x8725d107c155b1ef34e3d303a88d62e0f8b797af689cfd08300019a1fc7f37f798cf57bf19f07a3fb4ae1b5a586b3cf38700000003b5ae8e42884efe015fd72dc8b708c389e220cdfa5000000000001af2e156edf5ae1e31ad1c552764f6932afec30000000000001099374599a8b527db6ced68c7012ce260ec7000000000000006715b2dbfd94adfa6208f740aade4f736570000000000000031e6c7b03ee23e403e5bdd6eecd3071524900000000000000011f7047dc11f7047db823ee08fb823ee0900000000000000000e068dfd2329d27cb68cf2b358478c9f1000000000000000002b5917c038db17f205717f33237f8e630000000000000000012f25f723540c0a8b1b3221e4df3136d00000000000000000072964c708c2bd3e67515abbefe1310f00000000000000000003190fd4f99b58d5b1e45a75af49d2b000000000000000000016eadc16826f2a614a9def2632d09d000000000000000000005a48ce719e2fd4de8b3ca48cf6e290000000000000000000018779fb3ae31fa9b3a66a39db7f3b000000000000000000001799f270d30d05743194b7d13945b000000000000000000000655029b8ad9ad507216910b62fa50000000000000000000003c3089a1141fe33f077dc308a49700000000000000000000004127120d7bcf91f3a8f4b3afa53000000000000000000000035903611f06c56247ad69693db100000000000000000000001e5c9eee6ac0e7c185020da9acf000000000000000000000007216790daa1e36d03b528cb5d1000000000000000000000005b3315f77fa91477e43fadfea9)
              else
                (198,0x32ae2e62e88022b9b3d56f215f3505145d44d8e1c73adee311)

private def digit (i : ℕ) : ℕ :=
  let p := block (i/24)
  (p.2 >>> (p.1 * (i%24))) % 2^p.1

private theorem start : Prefix digit 1 := by
  intro i h
  have e : i = 0 := by omega
  rw [e, show digit 0 = 2 by decide +kernel]
  exact Nat.prime_two

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests49 : List Test :=
  [⟨2,[0]⟩,
   ⟨2,[0]⟩,
   ⟨3,[0,1]⟩,
   ⟨2,[0,2]⟩,
   ⟨2,[0,1]⟩,
   ⟨3,[0]⟩,
   ⟨2,[0,1]⟩,
   ⟨5,[0,4]⟩,
   ⟨2,[0,3]⟩,
   ⟨3,[0,1,2]⟩,
   ⟨2,[0,1]⟩,
   ⟨6,[0,2]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨5,[0,8]⟩,
   ⟨2,[0,5]⟩,
   ⟨2,[0,9]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨7,[0,2,3]⟩,
   ⟨5,[0,1]⟩,
   ⟨3,[0,1,5]⟩,
   ⟨2,[0,12]⟩,
   ⟨3,[0,4]⟩,
   ⟨5,[0,1]⟩,
   ⟨2,[0,2]⟩,
   ⟨5,[0,1,6]⟩,
   ⟨2,[0,15]⟩,
   ⟨6,[0,1]⟩,
   ⟨3,[0,3]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨2,[0,2,5]⟩,
   ⟨3,[0,6]⟩,
   ⟨2,[0,1,8]⟩,
   ⟨2,[0,11]⟩,
   ⟨6,[0,1,2]⟩,
   ⟨5,[0,1,5]⟩,
   ⟨2,[0,1]⟩,
   ⟨5,[0,22]⟩,
   ⟨2,[0,13]⟩,
   ⟨2,[0,23]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨19,[0,2,7]⟩,
   ⟨5,[0,1]⟩,
   ⟨2,[0,3]⟩,
   ⟨3,[0,1,4]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨3,[0,1,11]⟩,
   ⟨2,[0,29]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done49 : Prefix digit 49 :=
  extend_run start tests49 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests97 : List Test :=
  [⟨6,[0,1,7]⟩,
   ⟨3,[0,9]⟩,
   ⟨7,[0,3,6]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨6,[0,2]⟩,
   ⟨3,[0]⟩,
   ⟨5,[0,31]⟩,
   ⟨2,[0,18]⟩,
   ⟨6,[0,1,2]⟩,
   ⟨5,[0,1,8]⟩,
   ⟨3,[0,2,3]⟩,
   ⟨3,[0,1,14]⟩,
   ⟨2,[0,20]⟩,
   ⟨5,[0,1,6]⟩,
   ⟨17,[0,2,10]⟩,
   ⟨10,[0,1,5]⟩,
   ⟨2,[0,21]⟩,
   ⟨3,[0,1,2,4]⟩,
   ⟨10,[0,1,3]⟩,
   ⟨2,[0,39]⟩,
   ⟨2,[0,1,9]⟩,
   ⟨3,[0,4]⟩,
   ⟨7,[0,40]⟩,
   ⟨6,[0,1,17]⟩,
   ⟨2,[0,1,10]⟩,
   ⟨2,[0,1,3]⟩,
   ⟨5,[0,42]⟩,
   ⟨2,[0,24]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨3,[0,2]⟩,
   ⟨21,[0,1,6]⟩,
   ⟨2,[0,4,7]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨7,[0,2,13]⟩,
   ⟨5,[0,1]⟩,
   ⟨15,[0,1,20]⟩,
   ⟨2,[0,5,6]⟩,
   ⟨3,[0,3]⟩,
   ⟨13,[0,1,7]⟩,
   ⟨2,[0,2,8]⟩,
   ⟨3,[0,1,3,4]⟩,
   ⟨2,[0,50]⟩,
   ⟨13,[0,51]⟩,
   ⟨3,[0,1]⟩,
   ⟨2,[0,2,3]⟩,
   ⟨7,[0,1,22]⟩,
   ⟨5,[0,53]⟩,
   ⟨2,[0,30]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done97 : Prefix digit 97 :=
  extend_run done49 tests97 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests145 : List Test :=
  [⟨3,[0,2,5]⟩,
   ⟨2,[0,1,9]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨2,[0,1,3,5]⟩,
   ⟨2,[0,33]⟩,
   ⟨2,[0,59]⟩,
   ⟨3,[0,19]⟩,
   ⟨3,[0,1,2,7]⟩,
   ⟨5,[0,1]⟩,
   ⟨2,[0,61]⟩,
   ⟨3,[0,11]⟩,
   ⟨7,[0,5,8]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨3,[0,1,25]⟩,
   ⟨2,[0,1,6]⟩,
   ⟨3,[0,3,4]⟩,
   ⟨2,[0,1,26]⟩,
   ⟨3,[0,1,2,3]⟩,
   ⟨3,[0,2]⟩,
   ⟨11,[0,1,27]⟩,
   ⟨5,[0,6,7]⟩,
   ⟨2,[0,37]⟩,
   ⟨2,[0,3,14]⟩,
   ⟨2,[0,1,2,4]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨2,[0,5]⟩,
   ⟨5,[0,4,10]⟩,
   ⟨3,[0,1,2,8]⟩,
   ⟨2,[0,2,3]⟩,
   ⟨2,[0,1,16]⟩,
   ⟨11,[0,71]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨6,[0,1,17]⟩,
   ⟨3,[0,1,12]⟩,
   ⟨5,[0,3,15]⟩,
   ⟨3,[0,1,2]⟩,
   ⟨2,[0,1,3]⟩,
   ⟨6,[0,2,7]⟩,
   ⟨11,[0,1]⟩,
   ⟨2,[0,43]⟩,
   ⟨2,[0,1,31]⟩,
   ⟨2,[0,45]⟩,
   ⟨3,[0,25]⟩,
   ⟨3,[0,1,2]⟩,
   ⟨2,[0,2,12]⟩,
   ⟨3,[0,1,32]⟩,
   ⟨2,[0,3,16]⟩,
   ⟨2,[0,1,8]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done145 : Prefix digit 145 :=
  extend_run done97 tests145 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests193 : List Test :=
  [⟨11,[0,80]⟩,
   ⟨2,[0,1,19]⟩,
   ⟨3,[0,27]⟩,
   ⟨2,[0,1,4,5]⟩,
   ⟨5,[0,82]⟩,
   ⟨2,[0,1,20]⟩,
   ⟨3,[0,2,4]⟩,
   ⟨2,[0,1,3]⟩,
   ⟨5,[0,85]⟩,
   ⟨2,[0,1,35]⟩,
   ⟨17,[0,2,3,5]⟩,
   ⟨7,[0,1,6]⟩,
   ⟨3,[0,9]⟩,
   ⟨5,[0,1,5]⟩,
   ⟨2,[0,2,14]⟩,
   ⟨2,[0,4,13]⟩,
   ⟨3,[0,3,6]⟩,
   ⟨5,[0,1,3,8]⟩,
   ⟨6,[0,2,24]⟩,
   ⟨3,[0,17]⟩,
   ⟨5,[0,93]⟩,
   ⟨6,[0,1,2,4]⟩,
   ⟨7,[0,1,22]⟩,
   ⟨11,[0,1,3]⟩,
   ⟨3,[0,4,8]⟩,
   ⟨2,[0,96]⟩,
   ⟨10,[0,1,2,6]⟩,
   ⟨14,[0,2,26]⟩,
   ⟨5,[0,1,13]⟩,
   ⟨3,[0,1,39]⟩,
   ⟨3,[0,31]⟩,
   ⟨7,[0,1,2,3]⟩,
   ⟨2,[0,2,15]⟩,
   ⟨3,[0,1,16]⟩,
   ⟨6,[0,1,23]⟩,
   ⟨3,[0,1,41]⟩,
   ⟨2,[0,2,28]⟩,
   ⟨5,[0,1,3,5]⟩,
   ⟨3,[0,32]⟩,
   ⟨5,[0,7,9]⟩,
   ⟨2,[0,58]⟩,
   ⟨2,[0,1,10]⟩,
   ⟨2,[0,1,4,6]⟩,
   ⟨11,[0,1,14]⟩,
   ⟨17,[0,2,8]⟩,
   ⟨5,[0,1]⟩,
   ⟨5,[0,3,22]⟩,
   ⟨2,[0,1,2,5]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done193 : Prefix digit 193 :=
  extend_run done145 tests193 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests241 : List Test :=
  [⟨7,[0,2,16]⟩,
   ⟨2,[0,107]⟩,
   ⟨3,[0,34]⟩,
   ⟨11,[0,1,2]⟩,
   ⟨2,[0,1,25]⟩,
   ⟨3,[0,7]⟩,
   ⟨5,[0,5,14]⟩,
   ⟨2,[0,62]⟩,
   ⟨3,[0,1,2,12]⟩,
   ⟨2,[0,1,26]⟩,
   ⟨7,[0,1,5]⟩,
   ⟨2,[0,6,11]⟩,
   ⟨2,[0,4,9]⟩,
   ⟨3,[0,1,19]⟩,
   ⟨2,[0,115]⟩,
   ⟨6,[0,3,8]⟩,
   ⟨2,[0,1,2,13]⟩,
   ⟨10,[0,1]⟩,
   ⟨2,[0,2,5]⟩,
   ⟨6,[0,1,3,10]⟩,
   ⟨13,[0,1,2,4]⟩,
   ⟨3,[0,1,5,6]⟩,
   ⟨3,[0,2,6]⟩,
   ⟨5,[0,123]⟩,
   ⟨2,[0,3]⟩,
   ⟨2,[0,1,2,8]⟩,
   ⟨3,[0,1,21]⟩,
   ⟨2,[0,8,10]⟩,
   ⟨6,[0,1,3,6]⟩,
   ⟨3,[0,40]⟩,
   ⟨7,[0,127]⟩,
   ⟨2,[0,2,9]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨3,[0,1]⟩,
   ⟨6,[0,1,2,3]⟩,
   ⟨2,[0,1,5,7]⟩,
   ⟨2,[0,73]⟩,
   ⟨2,[0,3,27]⟩,
   ⟨11,[0,2,35]⟩,
   ⟨2,[0,134]⟩,
   ⟨2,[0,1,2,6]⟩,
   ⟨5,[0,1,54]⟩,
   ⟨2,[0,1,13]⟩,
   ⟨19,[0,7,12]⟩,
   ⟨3,[0,1,9]⟩,
   ⟨2,[0,2,36]⟩,
   ⟨3,[0,1,55]⟩,
   ⟨5,[0,3,29]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done241 : Prefix digit 241 :=
  extend_run done193 tests241 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests289 : List Test :=
  [⟨11,[0,1,3,7]⟩,
   ⟨3,[0,2]⟩,
   ⟨5,[0,4,20]⟩,
   ⟨7,[0,1,18]⟩,
   ⟨3,[0,5,10]⟩,
   ⟨2,[0,139]⟩,
   ⟨3,[0,1,58]⟩,
   ⟨2,[0,1,33]⟩,
   ⟨2,[0,1,14]⟩,
   ⟨3,[0,15]⟩,
   ⟨3,[0,1,60]⟩,
   ⟨3,[0,3,17]⟩,
   ⟨3,[0,1,3,12]⟩,
   ⟨2,[0,83]⟩,
   ⟨2,[0,1,2,9]⟩,
   ⟨2,[0,1,24]⟩,
   ⟨5,[0,1,11]⟩,
   ⟨10,[0,1,4]⟩,
   ⟨2,[0,7,14]⟩,
   ⟨6,[0,1,34]⟩,
   ⟨11,[0,1,2]⟩,
   ⟨6,[0,2,41]⟩,
   ⟨5,[0,155]⟩,
   ⟨3,[0,1,2,17]⟩,
   ⟨2,[0,1,2,10]⟩,
   ⟨14,[0,2,4,6]⟩,
   ⟨10,[0,1,5]⟩,
   ⟨2,[0,3,18]⟩,
   ⟨3,[0,16]⟩,
   ⟨2,[0,2,7]⟩,
   ⟨2,[0,161]⟩,
   ⟨2,[0,2,43]⟩,
   ⟨5,[0,1,3,8]⟩,
   ⟨3,[0,1,2,5]⟩,
   ⟨2,[0,8,13]⟩,
   ⟨2,[0,1,66]⟩,
   ⟨5,[0,1,22]⟩,
   ⟨3,[0,1,11]⟩,
   ⟨5,[0,3,4,5]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨2,[0,169]⟩,
   ⟨2,[0,1,5]⟩,
   ⟨2,[0,1,7]⟩,
   ⟨5,[0,172]⟩,
   ⟨2,[0,4,14]⟩,
   ⟨3,[0,2,5]⟩,
   ⟨5,[0,3,34]⟩,
   ⟨2,[0,175]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done289 : Prefix digit 289 :=
  extend_run done241 tests289 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests337 : List Test :=
  [⟨5,[0,1,4]⟩,
   ⟨2,[0,1,2,19]⟩,
   ⟨10,[0,1,23]⟩,
   ⟨23,[0,1,2]⟩,
   ⟨7,[0,1,4]⟩,
   ⟨5,[0,184]⟩,
   ⟨2,[0,1,2,11]⟩,
   ⟨3,[0,1,73]⟩,
   ⟨2,[0,7,16]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨2,[0,4,26]⟩,
   ⟨3,[0,19]⟩,
   ⟨7,[0,1,2,7]⟩,
   ⟨2,[0,1,42]⟩,
   ⟨2,[0,105]⟩,
   ⟨3,[0,1,2,3,4]⟩,
   ⟨2,[0,4,15]⟩,
   ⟨7,[0,1,2,5]⟩,
   ⟨2,[0,7,10]⟩,
   ⟨2,[0,1,2,21]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨2,[0,1,45]⟩,
   ⟨3,[0,5,8]⟩,
   ⟨6,[0,2,52]⟩,
   ⟨2,[0,1,3,9]⟩,
   ⟨6,[0,2,17]⟩,
   ⟨2,[0,200]⟩,
   ⟨2,[0,1,32]⟩,
   ⟨17,[0,1,2,3]⟩,
   ⟨2,[0,2,4,8]⟩,
   ⟨2,[0,1,14]⟩,
   ⟨6,[0,1,2,6]⟩,
   ⟨2,[0,1,19]⟩,
   ⟨2,[0,208]⟩,
   ⟨7,[0,2,3,11]⟩,
   ⟨7,[0,1]⟩,
   ⟨2,[0,2,31]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨3,[0,22]⟩,
   ⟨5,[0,4]⟩,
   ⟨2,[0,1,47]⟩,
   ⟨2,[0,7,19]⟩,
   ⟨2,[0,1,4,12]⟩,
   ⟨7,[0,2,57]⟩,
   ⟨3,[0,1,35]⟩,
   ⟨3,[0,4,10]⟩,
   ⟨3,[0,1,2,3,5]⟩,
   ⟨2,[0,2,32]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done337 : Prefix digit 337 :=
  extend_run done289 tests337 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests385 : List Test :=
  [⟨3,[0,13]⟩,
   ⟨3,[0,1,88]⟩,
   ⟨2,[0,1,50]⟩,
   ⟨3,[0,2,3]⟩,
   ⟨2,[0,1,90]⟩,
   ⟨2,[0,126]⟩,
   ⟨2,[0,2,4,5]⟩,
   ⟨7,[0,223]⟩,
   ⟨3,[0,41]⟩,
   ⟨5,[0,1]⟩,
   ⟨5,[0,3,4,7]⟩,
   ⟨2,[0,5,29]⟩,
   ⟨13,[0,1,12]⟩,
   ⟨10,[0,1,2,4]⟩,
   ⟨17,[0,230]⟩,
   ⟨14,[0,1,2]⟩,
   ⟨2,[0,1,4,8]⟩,
   ⟨11,[0,1,30]⟩,
   ⟨2,[0,1,3,20]⟩,
   ⟨2,[0,8,18]⟩,
   ⟨3,[0,43]⟩,
   ⟨6,[0,1,3,11]⟩,
   ⟨7,[0,236]⟩,
   ⟨7,[0,1,2,5]⟩,
   ⟨3,[0,1,6,10]⟩,
   ⟨7,[0,1,4]⟩,
   ⟨2,[0,242]⟩,
   ⟨5,[0,1,18]⟩,
   ⟨6,[0,2,5]⟩,
   ⟨2,[0,1,57]⟩,
   ⟨3,[0,4,11]⟩,
   ⟨2,[0,6,24]⟩,
   ⟨6,[0,1,2,4]⟩,
   ⟨2,[0,4,35]⟩,
   ⟨3,[0,5]⟩,
   ⟨3,[0,1,2,11]⟩,
   ⟨11,[0,8,20]⟩,
   ⟨22,[0,1,2,3]⟩,
   ⟨3,[0,3,4]⟩,
   ⟨3,[0,1,2,29]⟩,
   ⟨5,[0,5,31]⟩,
   ⟨7,[0,1]⟩,
   ⟨2,[0,254]⟩,
   ⟨2,[0,1,6]⟩,
   ⟨2,[0,2,69]⟩,
   ⟨2,[0,1,61]⟩,
   ⟨5,[0,12,13]⟩,
   ⟨17,[0,1,3]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done385 : Prefix digit 385 :=
  extend_run done337 tests385 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests433 : List Test :=
  [⟨2,[0,152]⟩,
   ⟨2,[0,9,17]⟩,
   ⟨2,[0,1,2,3,6]⟩,
   ⟨3,[0,1,45]⟩,
   ⟨3,[0,86]⟩,
   ⟨2,[0,1,3,13]⟩,
   ⟨3,[0,29]⟩,
   ⟨5,[0,262]⟩,
   ⟨15,[0,1,2,4]⟩,
   ⟨2,[0,1,25]⟩,
   ⟨2,[0,1,110]⟩,
   ⟨2,[0,10,16]⟩,
   ⟨13,[0,2,72]⟩,
   ⟨5,[0,1,3,4]⟩,
   ⟨2,[0,2,11]⟩,
   ⟨7,[0,4,5]⟩,
   ⟨7,[0,1,3,23]⟩,
   ⟨3,[0,2,14]⟩,
   ⟨5,[0,3,56]⟩,
   ⟨2,[0,269]⟩,
   ⟨2,[0,5,20]⟩,
   ⟨3,[0,2,42]⟩,
   ⟨5,[0,1,115]⟩,
   ⟨2,[0,2,3,4]⟩,
   ⟨2,[0,1,27]⟩,
   ⟨5,[0,272]⟩,
   ⟨2,[0,1,6,7]⟩,
   ⟨13,[0,2,24]⟩,
   ⟨11,[0,1]⟩,
   ⟨2,[0,6,16]⟩,
   ⟨2,[0,1,2,18]⟩,
   ⟨3,[0,1,4,17]⟩,
   ⟨2,[0,1,4,10]⟩,
   ⟨2,[0,1,123]⟩,
   ⟨5,[0,284]⟩,
   ⟨3,[0,1,3,4]⟩,
   ⟨5,[0,1,9]⟩,
   ⟨3,[0,6,10]⟩,
   ⟨2,[0,3,35]⟩,
   ⟨3,[0,1,2,14]⟩,
   ⟨3,[0,2,15]⟩,
   ⟨2,[0,1,2,19]⟩,
   ⟨7,[0,2,3,17]⟩,
   ⟨3,[0,1,3,26]⟩,
   ⟨2,[0,1,128]⟩,
   ⟨2,[0,182]⟩,
   ⟨2,[0,3,36]⟩,
   ⟨3,[0,1,4,18]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done433 : Prefix digit 433 :=
  extend_run done385 tests433 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests481 : List Test :=
  [⟨3,[0,1,5,7]⟩,
   ⟨5,[0,8,24]⟩,
   ⟨2,[0,1,22]⟩,
   ⟨2,[0,187]⟩,
   ⟨2,[0,1,132]⟩,
   ⟨3,[0,1,53]⟩,
   ⟨11,[0,1,2,7]⟩,
   ⟨3,[0,1,134]⟩,
   ⟨5,[0,9,21]⟩,
   ⟨11,[0,1,2,6]⟩,
   ⟨5,[0,1,75]⟩,
   ⟨2,[0,1,2,3,4]⟩,
   ⟨5,[0,4,46]⟩,
   ⟨3,[0,1,2,10]⟩,
   ⟨15,[0,1,24]⟩,
   ⟨2,[0,2,3,18]⟩,
   ⟨5,[0,3,5]⟩,
   ⟨2,[0,1,78]⟩,
   ⟨3,[0,1,2,3,8]⟩,
   ⟨2,[0,8,15]⟩,
   ⟨6,[0,2,6,9]⟩,
   ⟨3,[0,112]⟩,
   ⟨7,[0,3,70]⟩,
   ⟨6,[0,1,2,4]⟩,
   ⟨11,[0,1,8]⟩,
   ⟨2,[0,1,58]⟩,
   ⟨3,[0,2,53]⟩,
   ⟨2,[0,1,14]⟩,
   ⟨6,[0,1,2,6]⟩,
   ⟨19,[0,1,19]⟩,
   ⟨5,[0,3,8]⟩,
   ⟨6,[0,1,3,12]⟩,
   ⟨2,[0,1,149]⟩,
   ⟨17,[0,1,3,10]⟩,
   ⟨2,[0,1,5,18]⟩,
   ⟨7,[0,2,98]⟩,
   ⟨2,[0,2,55]⟩,
   ⟨7,[0,3,5,9]⟩,
   ⟨7,[0,1,2,4]⟩,
   ⟨2,[0,214]⟩,
   ⟨3,[0,1,4]⟩,
   ⟨11,[0,2,27]⟩,
   ⟨3,[0,2,56]⟩,
   ⟨7,[0,330]⟩,
   ⟨3,[0,1,6,15]⟩,
   ⟨5,[0,1,4,12]⟩,
   ⟨3,[0,1,3,13]⟩,
   ⟨3,[0,1,4,22]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done481 : Prefix digit 481 :=
  extend_run done433 tests481 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests529 : List Test :=
  [⟨2,[0,336]⟩,
   ⟨13,[0,10,23]⟩,
   ⟨11,[0,1,2,8]⟩,
   ⟨5,[0,1,62]⟩,
   ⟨10,[0,2,3,21]⟩,
   ⟨13,[0,1,9]⟩,
   ⟨2,[0,3,45]⟩,
   ⟨5,[0,1,158]⟩,
   ⟨3,[0,1,159]⟩,
   ⟨2,[0,1,8,12]⟩,
   ⟨3,[0,2,9]⟩,
   ⟨2,[0,1,163]⟩,
   ⟨6,[0,1,3,33]⟩,
   ⟨3,[0,6,13]⟩,
   ⟨3,[0,2,61]⟩,
   ⟨5,[0,5,48]⟩,
   ⟨5,[0,1,95]⟩,
   ⟨2,[0,6,23]⟩,
   ⟨10,[0,1,4,8]⟩,
   ⟨17,[0,1,169]⟩,
   ⟨2,[0,2,17]⟩,
   ⟨2,[0,2,111]⟩,
   ⟨5,[0,11,22]⟩,
   ⟨2,[0,235]⟩,
   ⟨3,[0,1,173]⟩,
   ⟨2,[0,3,85]⟩,
   ⟨3,[0,2,63]⟩,
   ⟨5,[0,1,68]⟩,
   ⟨2,[0,237]⟩,
   ⟨11,[0,1,2,4,7]⟩,
   ⟨2,[0,1,98]⟩,
   ⟨10,[0,1,2,3]⟩,
   ⟨3,[0,77]⟩,
   ⟨19,[0,1,2,15]⟩,
   ⟨2,[0,1,178]⟩,
   ⟨3,[0,5,10]⟩,
   ⟨3,[0,1,2,13]⟩,
   ⟨2,[0,1,3,4]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨2,[0,2,4,16]⟩,
   ⟨6,[0,2,37]⟩,
   ⟨17,[0,2,31]⟩,
   ⟨5,[0,1,32]⟩,
   ⟨2,[0,371]⟩,
   ⟨6,[0,1,2,11]⟩,
   ⟨5,[0,1,33]⟩,
   ⟨3,[0,4,7]⟩,
   ⟨5,[0,1,186]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done529 : Prefix digit 529 :=
  extend_run done481 tests529 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests577 : List Test :=
  [⟨2,[0,1,5,13]⟩,
   ⟨11,[0,373]⟩,
   ⟨3,[0,2,5]⟩,
   ⟨2,[0,375]⟩,
   ⟨2,[0,1,2,29]⟩,
   ⟨3,[0,1,74]⟩,
   ⟨5,[0,14,20]⟩,
   ⟨7,[0,2,124]⟩,
   ⟨2,[0,1,43]⟩,
   ⟨3,[0,28]⟩,
   ⟨5,[0,381]⟩,
   ⟨6,[0,1,2,50]⟩,
   ⟨2,[0,1,192]⟩,
   ⟨3,[0,1,6,8]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨2,[0,1,7,10]⟩,
   ⟨7,[0,2,4,5]⟩,
   ⟨3,[0,9,10]⟩,
   ⟨2,[0,2,3,26]⟩,
   ⟨2,[0,1,78]⟩,
   ⟨6,[0,1,5,14]⟩,
   ⟨2,[0,1,2,5,7]⟩,
   ⟨2,[0,2,34]⟩,
   ⟨2,[0,1,3,23]⟩,
   ⟨7,[0,1,5]⟩,
   ⟨2,[0,402]⟩,
   ⟨7,[0,1,36]⟩,
   ⟨2,[0,3,4]⟩,
   ⟨13,[0,1,2,3]⟩,
   ⟨3,[0,1,207]⟩,
   ⟨5,[0,408]⟩,
   ⟨5,[0,410]⟩,
   ⟨3,[0,92]⟩,
   ⟨2,[0,4,40]⟩,
   ⟨2,[0,3,102]⟩,
   ⟨2,[0,1,120]⟩,
   ⟨6,[0,1,2,15]⟩,
   ⟨5,[0,1,214]⟩,
   ⟨14,[0,1,2,23]⟩,
   ⟨2,[0,1,4,17]⟩,
   ⟨3,[0,1,6,21]⟩,
   ⟨17,[0,1,67]⟩,
   ⟨6,[0,1,2]⟩,
   ⟨7,[0,1,7]⟩,
   ⟨2,[0,5,65]⟩,
   ⟨3,[0,1,6]⟩,
   ⟨3,[0,1,218]⟩,
   ⟨3,[0,1,2,58]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done577 : Prefix digit 577 :=
  extend_run done529 tests577 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests625 : List Test :=
  [⟨6,[0,1,3,4]⟩,
   ⟨2,[0,3,13]⟩,
   ⟨5,[0,12,26]⟩,
   ⟨6,[0,1,2,14]⟩,
   ⟨7,[0,2,6]⟩,
   ⟨2,[0,1,219]⟩,
   ⟨2,[0,1,220]⟩,
   ⟨6,[0,1,2,4,5]⟩,
   ⟨3,[0,1,222]⟩,
   ⟨2,[0,7,48]⟩,
   ⟨17,[0,1,2]⟩,
   ⟨3,[0,1,4,31]⟩,
   ⟨5,[0,17,19]⟩,
   ⟨2,[0,4,44]⟩,
   ⟨2,[0,1,52]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨2,[0,2,7,8]⟩,
   ⟨11,[0,1,3,4,7]⟩,
   ⟨5,[0,3,6,11]⟩,
   ⟨2,[0,14]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨2,[0,2,6,15]⟩,
   ⟨5,[0,1,132]⟩,
   ⟨7,[0,1,5,9]⟩,
   ⟨3,[0,1,231]⟩,
   ⟨6,[0,1,11,12]⟩,
   ⟨6,[0,1,3,28]⟩,
   ⟨7,[0,2,3,7]⟩,
   ⟨3,[0,1,237]⟩,
   ⟨2,[0,1,2,36]⟩,
   ⟨7,[0,2,8,12]⟩,
   ⟨2,[0,3,67]⟩,
   ⟨3,[0,2,4,13]⟩,
   ⟨3,[0,1,7,22]⟩,
   ⟨3,[0,194]⟩,
   ⟨2,[0,7,53]⟩,
   ⟨2,[0,1,23]⟩,
   ⟨2,[0,1,2,3,8]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨5,[0,7,54]⟩,
   ⟨11,[0,2,4,23]⟩,
   ⟨3,[0,1,2,28]⟩,
   ⟨5,[0,1,79]⟩,
   ⟨5,[0,3,4]⟩,
   ⟨3,[0,1,2,3,14]⟩,
   ⟨2,[0,4,12]⟩,
   ⟨2,[0,1,144]⟩,
   ⟨3,[0,2,95]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done625 : Prefix digit 625 :=
  extend_run done577 tests625 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests673 : List Test :=
  [⟨5,[0,14,28]⟩,
   ⟨2,[0,8,47]⟩,
   ⟨7,[0,2,5,21]⟩,
   ⟨2,[0,2,26]⟩,
   ⟨3,[0,1,6,25]⟩,
   ⟨7,[0,1,2,13]⟩,
   ⟨7,[0,1,4,21]⟩,
   ⟨5,[0,1,5,18]⟩,
   ⟨5,[0,3,27]⟩,
   ⟨23,[0,470]⟩,
   ⟨2,[0,326]⟩,
   ⟨7,[0,1,2,19]⟩,
   ⟨10,[0,2,3,4]⟩,
   ⟨5,[0,4,6,9]⟩,
   ⟨3,[0,215]⟩,
   ⟨2,[0,1,2,4]⟩,
   ⟨3,[0,216]⟩,
   ⟨5,[0,1,4,22]⟩,
   ⟨2,[0,5,46]⟩,
   ⟨5,[0,8,52]⟩,
   ⟨2,[0,14,16]⟩,
   ⟨3,[0,3,77]⟩,
   ⟨2,[0,1,2,3,15]⟩,
   ⟨5,[0,3,4,20]⟩,
   ⟨13,[0,1,2]⟩,
   ⟨3,[0,1,2,5,9]⟩,
   ⟨2,[0,1,8,12]⟩,
   ⟨10,[0,1,4]⟩,
   ⟨3,[0,1,7,26]⟩,
   ⟨5,[0,13,32]⟩,
   ⟨5,[0,496]⟩,
   ⟨2,[0,5,88]⟩,
   ⟨3,[0,2,4]⟩,
   ⟨3,[0,2,62]⟩,
   ⟨7,[0,1,4,6]⟩,
   ⟨2,[0,1,172]⟩,
   ⟨26,[0,1,2,3,16]⟩,
   ⟨3,[0,2,10]⟩,
   ⟨2,[0,358]⟩,
   ⟨23,[0,6,72]⟩,
   ⟨2,[0,509]⟩,
   ⟨14,[0,1,2,4,7]⟩,
   ⟨5,[0,1,50]⟩,
   ⟨11,[0,1,2,3]⟩,
   ⟨2,[0,2,5,24]⟩,
   ⟨2,[0,1,125]⟩,
   ⟨14,[0,2,3,41]⟩,
   ⟨7,[0,1,8]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done673 : Prefix digit 673 :=
  extend_run done625 tests673 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests721 : List Test :=
  [⟨3,[0,1,9,20]⟩,
   ⟨3,[0,3,48]⟩,
   ⟨2,[0,1,4,43]⟩,
   ⟨2,[0,1,178]⟩,
   ⟨2,[0,3,5,19]⟩,
   ⟨7,[0,4,7,10]⟩,
   ⟨2,[0,521]⟩,
   ⟨2,[0,9,29]⟩,
   ⟨2,[0,7,68]⟩,
   ⟨3,[0,3,16]⟩,
   ⟨6,[0,1,185]⟩,
   ⟨2,[0,1,5,7]⟩,
   ⟨2,[0,1,2,34]⟩,
   ⟨11,[0,1,2,3]⟩,
   ⟨2,[0,2,56]⟩,
   ⟨5,[0,1,102]⟩,
   ⟨7,[0,1,14]⟩,
   ⟨3,[0,1,2,35]⟩,
   ⟨6,[0,1,2,87]⟩,
   ⟨23,[0,1,4,5]⟩,
   ⟨6,[0,1,302]⟩,
   ⟨2,[0,5,12]⟩,
   ⟨3,[0,1,305]⟩,
   ⟨2,[0,2,59]⟩,
   ⟨3,[0,2,4]⟩,
   ⟨19,[0,1,2,3,6]⟩,
   ⟨11,[0,1,2]⟩,
   ⟨5,[0,547]⟩,
   ⟨5,[0,1,78]⟩,
   ⟨3,[0,262]⟩,
   ⟨5,[0,4,120]⟩,
   ⟨2,[0,2,6,13]⟩,
   ⟨2,[0,6,83]⟩,
   ⟨10,[0,1,2,93]⟩,
   ⟨2,[0,1,32]⟩,
   ⟨2,[0,1,3,70]⟩,
   ⟨2,[0,1,144]⟩,
   ⟨2,[0,3,4,24]⟩,
   ⟨19,[0,2,5,8]⟩,
   ⟨2,[0,1,33]⟩,
   ⟨2,[0,15,19]⟩,
   ⟨2,[0,3,5,22]⟩,
   ⟨5,[0,1,46]⟩,
   ⟨10,[0,1,65]⟩,
   ⟨5,[0,5,106]⟩,
   ⟨2,[0,2,136]⟩,
   ⟨5,[0,1,209]⟩,
   ⟨3,[0,1,2,4,14]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done721 : Prefix digit 721 :=
  extend_run done673 tests721 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests769 : List Test :=
  [⟨3,[0,1,6]⟩,
   ⟨2,[0,2,4,5]⟩,
   ⟨10,[0,1,2,15]⟩,
   ⟨7,[0,1,4]⟩,
   ⟨5,[0,1,38]⟩,
   ⟨2,[0,9,58]⟩,
   ⟨2,[0,1,215]⟩,
   ⟨2,[0,3,194]⟩,
   ⟨19,[0,2,247]⟩,
   ⟨3,[0,97]⟩,
   ⟨3,[0,1,4,8]⟩,
   ⟨13,[0,1,6,12]⟩,
   ⟨2,[0,3,109]⟩,
   ⟨3,[0,1,64]⟩,
   ⟨2,[0,2,249]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨7,[0,1,2,19]⟩,
   ⟨7,[0,1,4,31]⟩,
   ⟨5,[0,589]⟩,
   ⟨11,[0,2,68]⟩,
   ⟨14,[0,1,128]⟩,
   ⟨2,[0,593]⟩,
   ⟨3,[0,1,2,4,15]⟩,
   ⟨2,[0,1,226]⟩,
   ⟨6,[0,1,3,80]⟩,
   ⟨2,[0,3,114]⟩,
   ⟨3,[0,2,5,6]⟩,
   ⟨6,[0,1,5,49]⟩,
   ⟨3,[0,2,4,12]⟩,
   ⟨13,[0,1,14]⟩,
   ⟨6,[0,1,234]⟩,
   ⟨6,[0,5,8,10]⟩,
   ⟨2,[0,1,10,25]⟩,
   ⟨2,[0,1,3,86]⟩,
   ⟨2,[0,1,3,48]⟩,
   ⟨3,[0,34]⟩,
   ⟨7,[0,612]⟩,
   ⟨11,[0,1,2,4,16]⟩,
   ⟨11,[0,1,2,12]⟩,
   ⟨2,[0,19,33]⟩,
   ⟨6,[0,2,94]⟩,
   ⟨3,[0,6,11]⟩,
   ⟨5,[0,1,73]⟩,
   ⟨2,[0,1,8,20]⟩,
   ⟨2,[0,4,156]⟩,
   ⟨3,[0,318]⟩,
   ⟨6,[0,1,251]⟩,
   ⟨3,[0,2,3,20]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done769 : Prefix digit 769 :=
  extend_run done721 tests769 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests817 : List Test :=
  [⟨5,[0,627]⟩,
   ⟨7,[0,1,2,13]⟩,
   ⟨3,[0,2,4,14]⟩,
   ⟨7,[0,1,6]⟩,
   ⟨10,[0,1,4,21]⟩,
   ⟨2,[0,1,10,29]⟩,
   ⟨12,[0,1,2,125]⟩,
   ⟨2,[0,5,79]⟩,
   ⟨5,[0,3,4,33]⟩,
   ⟨2,[0,2,3,62]⟩,
   ⟨5,[0,1,4,37]⟩,
   ⟨2,[0,1,6,46]⟩,
   ⟨15,[0,1,389]⟩,
   ⟨2,[0,1,3,54]⟩,
   ⟨2,[0,2,3,10]⟩,
   ⟨23,[0,1,393]⟩,
   ⟨13,[0,2,3,64]⟩,
   ⟨2,[0,4,95]⟩,
   ⟨3,[0,1,14,21]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨6,[0,2,301]⟩,
   ⟨2,[0,4,6,10]⟩,
   ⟨5,[0,1,117]⟩,
   ⟨3,[0,8,30]⟩,
   ⟨3,[0,1,2,4,19]⟩,
   ⟨5,[0,1,4,23]⟩,
   ⟨2,[0,17,24]⟩,
   ⟨14,[0,1,2]⟩,
   ⟨2,[0,5,89]⟩,
   ⟨7,[0,1,2,4,20]⟩,
   ⟨2,[0,1,6,51]⟩,
   ⟨2,[0,4,25]⟩,
   ⟨7,[0,1,2,3,5]⟩,
   ⟨5,[0,1,3,5,8]⟩,
   ⟨7,[0,1,2,81]⟩,
   ⟨3,[0,1,422]⟩,
   ⟨7,[0,1,2,3,4]⟩,
   ⟨3,[0,1,5,66]⟩,
   ⟨11,[0,678]⟩,
   ⟨5,[0,3,6,28]⟩,
   ⟨13,[0,1,2,3,10]⟩,
   ⟨2,[0,1,5,38]⟩,
   ⟨2,[0,526]⟩,
   ⟨11,[0,1,2,3]⟩,
   ⟨5,[0,687]⟩,
   ⟨3,[0,2,7,19]⟩,
   ⟨2,[0,27,30]⟩,
   ⟨26,[0,2,333]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done817 : Prefix digit 817 :=
  extend_run done769 tests817 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests865 : List Test :=
  [⟨2,[0,15,31]⟩,
   ⟨5,[0,6,142]⟩,
   ⟨19,[0,2,341]⟩,
   ⟨2,[0,697]⟩,
   ⟨2,[0,1,2,160]⟩,
   ⟨2,[0,1,3,29]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨13,[0,1,2,15]⟩,
   ⟨5,[0,1,5,72]⟩,
   ⟨3,[0,1,2,4,9]⟩,
   ⟨22,[0,1,3,7]⟩,
   ⟨2,[0,1,2,5]⟩,
   ⟨2,[0,2,6,39]⟩,
   ⟨2,[0,2,349]⟩,
   ⟨10,[0,1,2,6,9]⟩,
   ⟨5,[0,1,4,29]⟩,
   ⟨2,[0,1,58]⟩,
   ⟨3,[0,2,4,6]⟩,
   ⟨2,[0,1,3,6]⟩,
   ⟨21,[0,1,2,6,16]⟩,
   ⟨5,[0,1,5,13]⟩,
   ⟨2,[0,1,2,7]⟩,
   ⟨2,[0,2,3,5,6]⟩,
   ⟨2,[0,1,106]⟩,
   ⟨2,[0,1,6,36]⟩,
   ⟨2,[0,1,5,32]⟩,
   ⟨7,[0,9,104]⟩,
   ⟨3,[0,1,2,4,25]⟩,
   ⟨2,[0,730]⟩,
   ⟨7,[0,1,4,30]⟩,
   ⟨3,[0,175]⟩,
   ⟨2,[0,1,5,82]⟩,
   ⟨3,[0,3,13]⟩,
   ⟨3,[0,8]⟩,
   ⟨5,[0,735]⟩,
   ⟨7,[0,2,3,6,9]⟩,
   ⟨10,[0,4,5]⟩,
   ⟨2,[0,1,492]⟩,
   ⟨2,[0,594]⟩,
   ⟨5,[0,1,93]⟩,
   ⟨11,[0,1,5,7]⟩,
   ⟨5,[0,1,228]⟩,
   ⟨3,[0,1,278]⟩,
   ⟨5,[0,1,14]⟩,
   ⟨2,[0,603]⟩,
   ⟨3,[0,189]⟩,
   ⟨3,[0,1,5,91]⟩,
   ⟨2,[0,4,251]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done865 : Prefix digit 865 :=
  extend_run done817 tests865 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests913 : List Test :=
  [⟨3,[0,448]⟩,
   ⟨3,[0,1,288]⟩,
   ⟨2,[0,610]⟩,
   ⟨3,[0,1,2,4,8]⟩,
   ⟨3,[0,195]⟩,
   ⟨2,[0,1,177]⟩,
   ⟨6,[0,1,2,3,17]⟩,
   ⟨2,[0,613]⟩,
   ⟨2,[0,1,3,157]⟩,
   ⟨3,[0,111]⟩,
   ⟨2,[0,1,2,55]⟩,
   ⟨7,[0,3,342]⟩,
   ⟨3,[0,1,294]⟩,
   ⟨3,[0,4,48]⟩,
   ⟨2,[0,1,131]⟩,
   ⟨2,[0,15,42]⟩,
   ⟨3,[0,207]⟩,
   ⟨2,[0,1,30]⟩,
   ⟨3,[0,1,3,28]⟩,
   ⟨17,[0,1,2,13]⟩,
   ⟨5,[0,1,254]⟩,
   ⟨5,[0,1,6]⟩,
   ⟨3,[0,1,15,31]⟩,
   ⟨2,[0,4,160]⟩,
   ⟨19,[0,1,2,9]⟩,
   ⟨2,[0,2,421]⟩,
   ⟨3,[0,468]⟩,
   ⟨2,[0,6,112]⟩,
   ⟨2,[0,1,137]⟩,
   ⟨7,[0,1,153]⟩,
   ⟨2,[0,23,52]⟩,
   ⟨5,[0,1,3,54]⟩,
   ⟨13,[0,1,312]⟩,
   ⟨2,[0,3,5,51]⟩,
   ⟨5,[0,3,14,18]⟩,
   ⟨3,[0,485]⟩,
   ⟨2,[0,786]⟩,
   ⟨3,[0,338]⟩,
   ⟨2,[0,1,2,6,9]⟩,
   ⟨3,[0,1,5,103]⟩,
   ⟨2,[0,2,17,20]⟩,
   ⟨2,[0,3,11,13]⟩,
   ⟨3,[0,1,16,30]⟩,
   ⟨2,[0,3,244]⟩,
   ⟨3,[0,1,3,5,22]⟩,
   ⟨7,[0,3,367]⟩,
   ⟨7,[0,3,10,27]⟩,
   ⟨2,[0,1,20,27]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done913 : Prefix digit 913 :=
  extend_run done865 tests913 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests961 : List Test :=
  [⟨3,[0,3,8,11]⟩,
   ⟨3,[0,1,2,241]⟩,
   ⟨7,[0,1,281]⟩,
   ⟨6,[0,2,4,85]⟩,
   ⟨3,[0,1,3,191]⟩,
   ⟨2,[0,21,63]⟩,
   ⟨3,[0,43]⟩,
   ⟨3,[0,11,38]⟩,
   ⟨2,[0,2,12,17]⟩,
   ⟨3,[0,8,32]⟩,
   ⟨2,[0,1,2,3,4]⟩,
   ⟨11,[0,1,9,34]⟩,
   ⟨3,[0,1,16,34]⟩,
   ⟨2,[0,32,43]⟩,
   ⟨2,[0,1,2,152]⟩,
   ⟨2,[0,1,3,14]⟩,
   ⟨2,[0,1,17,20]⟩,
   ⟨11,[0,1,102]⟩,
   ⟨2,[0,1,2,72]⟩,
   ⟨3,[0,254]⟩,
   ⟨3,[0,2,3,45]⟩,
   ⟨11,[0,1,3,4]⟩,
   ⟨3,[0,2,125]⟩,
   ⟨3,[0,1,2,4,7]⟩,
   ⟨11,[0,2,493]⟩,
   ⟨5,[0,830]⟩,
   ⟨2,[0,3,5,37]⟩,
   ⟨15,[0,1,11,18]⟩,
   ⟨5,[0,8,210]⟩,
   ⟨2,[0,709]⟩,
   ⟨2,[0,1,2,279]⟩,
   ⟨3,[0,1,4,155]⟩,
   ⟨3,[0,1,2,4,11]⟩,
   ⟨6,[0,1,2,4,10]⟩,
   ⟨3,[0,7,25]⟩,
   ⟨2,[0,1,5,6,14]⟩,
   ⟨2,[0,3,434]⟩,
   ⟨14,[0,2,4,5]⟩,
   ⟨3,[0,1,7,101]⟩,
   ⟨2,[0,5,12,17]⟩,
   ⟨3,[0,4,130]⟩,
   ⟨11,[0,6,12,14]⟩,
   ⟨3,[0,1,3,238]⟩,
   ⟨10,[0,1,4,7,15]⟩,
   ⟨3,[0,1,400]⟩,
   ⟨6,[0,2,145]⟩,
   ⟨2,[0,847]⟩,
   ⟨11,[0,1,2,29]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done961 : Prefix digit 961 :=
  extend_run done913 tests961 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1009 : List Test :=
  [⟨2,[0,1,3,139]⟩,
   ⟨6,[0,1,2,4,8]⟩,
   ⟨3,[0,3,4]⟩,
   ⟨19,[0,1,2,8]⟩,
   ⟨13,[0,3,454]⟩,
   ⟨5,[0,1,12,59]⟩,
   ⟨3,[0,1,407]⟩,
   ⟨2,[0,2,3,166]⟩,
   ⟨2,[0,2,537]⟩,
   ⟨3,[0,1,4,5]⟩,
   ⟨3,[0,1,2,3,11]⟩,
   ⟨3,[0,2,3,4,8]⟩,
   ⟨2,[0,2,4,117]⟩,
   ⟨11,[0,9,201]⟩,
   ⟨2,[0,3,320]⟩,
   ⟨3,[0,1,5,26]⟩,
   ⟨2,[0,861]⟩,
   ⟨3,[0,2,13]⟩,
   ⟨19,[0,1,136]⟩,
   ⟨11,[0,864]⟩,
   ⟨3,[0,1,3,4,37]⟩,
   ⟨2,[0,754]⟩,
   ⟨2,[0,867]⟩,
   ⟨2,[0,4,36]⟩,
   ⟨2,[0,4,254]⟩,
   ⟨2,[0,872]⟩,
   ⟨5,[0,1,21,37]⟩,
   ⟨11,[0,2,3,186]⟩,
   ⟨2,[0,1,431]⟩,
   ⟨3,[0,1,4,78]⟩,
   ⟨3,[0,2,94]⟩,
   ⟨2,[0,1,2,4]⟩,
   ⟨3,[0,1,8,43]⟩,
   ⟨11,[0,2,567]⟩,
   ⟨2,[0,1,3,32]⟩,
   ⟨5,[0,1,689]⟩,
   ⟨6,[0,1,438]⟩,
   ⟨3,[0,1,5,69]⟩,
   ⟨7,[0,1,6]⟩,
   ⟨3,[0,2,175]⟩,
   ⟨6,[0,1,3,5,21]⟩,
   ⟨10,[0,1,3,54]⟩,
   ⟨6,[0,2,591]⟩,
   ⟨7,[0,1,2,4]⟩,
   ⟨3,[0,5,145]⟩,
   ⟨10,[0,1,2,164]⟩,
   ⟨2,[0,1,2,6,9]⟩,
   ⟨2,[0,1,16,30]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1009 : Prefix digit 1009 :=
  extend_run done961 tests1009 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1057 : List Test :=
  [⟨2,[0,6,329]⟩,
   ⟨11,[0,910]⟩,
   ⟨3,[0,3,10,15]⟩,
   ⟨5,[0,1,563]⟩,
   ⟨3,[0,1,725]⟩,
   ⟨5,[0,916]⟩,
   ⟨7,[0,2,3,45]⟩,
   ⟨2,[0,1,734]⟩,
   ⟨2,[0,2,4,5,19]⟩,
   ⟨5,[0,1,4,24]⟩,
   ⟨2,[0,1,3,314]⟩,
   ⟨2,[0,7,330]⟩,
   ⟨2,[0,1,3,142]⟩,
   ⟨26,[0,1,2,4,21]⟩,
   ⟨6,[0,1,4,23]⟩,
   ⟨14,[0,1,2,4]⟩,
   ⟨2,[0,3,560]⟩,
   ⟨17,[0,1,2,5,33]⟩,
   ⟨3,[0,1,18,57]⟩,
   ⟨15,[0,1,2,399]⟩,
   ⟨3,[0,5,9,11]⟩,
   ⟨2,[0,935]⟩,
   ⟨6,[0,1,68]⟩,
   ⟨6,[0,2,651]⟩,
   ⟨2,[0,7,21]⟩,
   ⟨22,[0,1,2,28]⟩,
   ⟨2,[0,3,579]⟩,
   ⟨7,[0,1,32]⟩,
   ⟨3,[0,1,2,4,71]⟩,
   ⟨17,[0,2,7]⟩,
   ⟨2,[0,1,3,220]⟩,
   ⟨29,[0,1,2,3,4,5]⟩,
   ⟨3,[0,7,77]⟩,
   ⟨13,[0,1,2,67]⟩,
   ⟨6,[0,1,3,33]⟩,
   ⟨13,[0,1,2,4,10]⟩,
   ⟨3,[0,5,194]⟩,
   ⟨11,[0,1,2,4,30]⟩,
   ⟨13,[0,1,2,3,7]⟩,
   ⟨5,[0,4,5,12]⟩,
   ⟨3,[0,10,31]⟩,
   ⟨3,[0,1,2,5,18]⟩,
   ⟨3,[0,2,10,15]⟩,
   ⟨3,[0,1,5,250]⟩,
   ⟨2,[0,1,4,13,14]⟩,
   ⟨2,[0,958]⟩,
   ⟨13,[0,1,2,29]⟩,
   ⟨2,[0,1,2,4,8]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1057 : Prefix digit 1057 :=
  extend_run done1009 tests1057 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1105 : List Test :=
  [⟨17,[0,965]⟩,
   ⟨3,[0,2,5,18]⟩,
   ⟨13,[0,974]⟩,
   ⟨11,[0,1,167]⟩,
   ⟨5,[0,5,485]⟩,
   ⟨2,[0,1,5,112]⟩,
   ⟨2,[0,35,91]⟩,
   ⟨3,[0,1,571]⟩,
   ⟨7,[0,977]⟩,
   ⟨3,[0,2,270]⟩,
   ⟨5,[0,1,4,43]⟩,
   ⟨19,[0,11,287]⟩,
   ⟨2,[0,1,2,465]⟩,
   ⟨6,[0,1,2,3,15]⟩,
   ⟨2,[0,2,4,220]⟩,
   ⟨2,[0,8,252]⟩,
   ⟨2,[0,2,3,298]⟩,
   ⟨2,[0,1,3,57]⟩,
   ⟨17,[0,1,2,4]⟩,
   ⟨2,[0,11,180]⟩,
   ⟨5,[0,5,12,35]⟩,
   ⟨10,[0,1,2,476]⟩,
   ⟨7,[0,1,104]⟩,
   ⟨3,[0,1,2,7,16]⟩,
   ⟨5,[0,32,113]⟩,
   ⟨7,[0,3,15,49]⟩,
   ⟨13,[0,2,736]⟩,
   ⟨6,[0,1,823]⟩,
   ⟨2,[0,6,460]⟩,
   ⟨14,[0,1,3,284]⟩,
   ⟨2,[0,3,508]⟩,
   ⟨10,[0,1,3,69]⟩,
   ⟨2,[0,2,596]⟩,
   ⟨2,[0,1,2,496]⟩,
   ⟨6,[0,1,621]⟩,
   ⟨3,[0,4,169]⟩,
   ⟨3,[0,2,8,24]⟩,
   ⟨2,[0,1,4,12]⟩,
   ⟨3,[0,789]⟩,
   ⟨3,[0,1,3,429]⟩,
   ⟨2,[0,1,3,6,54]⟩,
   ⟨3,[0,1,838]⟩,
   ⟨7,[0,1,2,4,6]⟩,
   ⟨10,[0,1,2,7,37]⟩,
   ⟨6,[0,1,719]⟩,
   ⟨7,[0,1,5,108]⟩,
   ⟨5,[0,5,551]⟩,
   ⟨2,[0,5,15,19]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1105 : Prefix digit 1105 :=
  extend_run done1057 tests1105 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1153 : List Test :=
  [⟨6,[0,2,112]⟩,
   ⟨7,[0,4,23,25]⟩,
   ⟨2,[0,2,6,193]⟩,
   ⟨2,[0,9,380]⟩,
   ⟨2,[0,17,144]⟩,
   ⟨2,[0,8,433]⟩,
   ⟨10,[0,1,2,87]⟩,
   ⟨7,[0,1,20,36]⟩,
   ⟨3,[0,7,217]⟩,
   ⟨2,[0,2,4,42]⟩,
   ⟨13,[0,1,595]⟩,
   ⟨6,[0,1,746]⟩,
   ⟨5,[0,1030]⟩,
   ⟨3,[0,2,5,83]⟩,
   ⟨13,[0,2,3,89]⟩,
   ⟨2,[0,10,397]⟩,
   ⟨2,[0,2,4,22]⟩,
   ⟨2,[0,1,38,49]⟩,
   ⟨3,[0,1,15]⟩,
   ⟨7,[0,8,10,37]⟩,
   ⟨5,[0,1,3,125]⟩,
   ⟨7,[0,6,541]⟩,
   ⟨6,[0,1,4,262]⟩,
   ⟨3,[0,1,4,392]⟩,
   ⟨3,[0,1,2,245]⟩,
   ⟨3,[0,1,690]⟩,
   ⟨14,[0,1,2,4,10]⟩,
   ⟨2,[0,8,12,31]⟩,
   ⟨3,[0,561]⟩,
   ⟨3,[0,1,3,60]⟩,
   ⟨7,[0,2,18,73]⟩,
   ⟨7,[0,1,8,9]⟩,
   ⟨7,[0,1,4,70]⟩,
   ⟨2,[0,1049]⟩,
   ⟨2,[0,2,809]⟩,
   ⟨11,[0,1,2,3,4,29]⟩,
   ⟨11,[0,1,2,3,63]⟩,
   ⟨3,[0,7,82]⟩,
   ⟨19,[0,2,7,218]⟩,
   ⟨2,[0,1051]⟩,
   ⟨3,[0,22,77]⟩,
   ⟨7,[0,1,2,15,22]⟩,
   ⟨12,[0,1,2,5,122]⟩,
   ⟨3,[0,2,8,9]⟩,
   ⟨3,[0,4,59]⟩,
   ⟨5,[0,1,7,310]⟩,
   ⟨3,[0,1,2,605]⟩,
   ⟨3,[0,2,543]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1153 : Prefix digit 1153 :=
  extend_run done1105 tests1153 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1201 : List Test :=
  [⟨13,[0,1059]⟩,
   ⟨2,[0,8,510]⟩,
   ⟨5,[0,1,17,45]⟩,
   ⟨7,[0,1,2,8,15]⟩,
   ⟨2,[0,4,684]⟩,
   ⟨3,[0,1,11,85]⟩,
   ⟨14,[0,4,5,173]⟩,
   ⟨6,[0,1,2,3,4,13]⟩,
   ⟨6,[0,1,729]⟩,
   ⟨2,[0,3,777]⟩,
   ⟨10,[0,1,674]⟩,
   ⟨2,[0,1,30,78]⟩,
   ⟨2,[0,50,121]⟩,
   ⟨2,[0,1,747]⟩,
   ⟨10,[0,2,3,440]⟩,
   ⟨7,[0,1,4,198]⟩,
   ⟨7,[0,1,2,180]⟩,
   ⟨3,[0,3,8]⟩,
   ⟨3,[0,1,932]⟩,
   ⟨3,[0,4,91]⟩,
   ⟨3,[0,1,753]⟩,
   ⟨14,[0,1,4,5]⟩,
   ⟨3,[0,1,4,15]⟩,
   ⟨7,[0,1,2,4,55]⟩,
   ⟨3,[0,1,516]⟩,
   ⟨2,[0,1,937]⟩,
   ⟨15,[0,2,3,4,49]⟩,
   ⟨11,[0,1,2,3,81]⟩,
   ⟨2,[0,2,3,4,88]⟩,
   ⟨19,[0,2,5,335]⟩,
   ⟨3,[0,1,4,10,16]⟩,
   ⟨5,[0,27,249]⟩,
   ⟨6,[0,2,154]⟩,
   ⟨7,[0,4,5,7,18]⟩,
   ⟨5,[0,1,405]⟩,
   ⟨2,[0,3,9,154]⟩,
   ⟨6,[0,1,2,4,6]⟩,
   ⟨12,[0,2,3,4,17]⟩,
   ⟨3,[0,2,4,12]⟩,
   ⟨3,[0,5,8,22]⟩,
   ⟨5,[0,1,5,147]⟩,
   ⟨2,[0,20,337]⟩,
   ⟨2,[0,1,2,4,12]⟩,
   ⟨3,[0,1,29,108]⟩,
   ⟨5,[0,1,4,6]⟩,
   ⟨2,[0,2,7,9,11]⟩,
   ⟨5,[0,1,6,38]⟩,
   ⟨2,[0,1018]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1201 : Prefix digit 1201 :=
  extend_run done1153 tests1201 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1249 : List Test :=
  [⟨3,[0,1,2,6,37]⟩,
   ⟨3,[0,679]⟩,
   ⟨2,[0,3,5,10,11]⟩,
   ⟨5,[0,1,4,7,38]⟩,
   ⟨6,[0,2,4,69]⟩,
   ⟨3,[0,1,2,712]⟩,
   ⟨2,[0,2,15,147]⟩,
   ⟨3,[0,1,4,10,50]⟩,
   ⟨13,[0,1126]⟩,
   ⟨2,[0,3,4,238]⟩,
   ⟨2,[0,2,5,268]⟩,
   ⟨3,[0,5,308]⟩,
   ⟨7,[0,1,2,119]⟩,
   ⟨2,[0,1,12,169]⟩,
   ⟨5,[0,1,776]⟩,
   ⟨5,[0,5,7,175]⟩,
   ⟨11,[0,1,330]⟩,
   ⟨3,[0,3,446]⟩,
   ⟨6,[0,1,2,3,4,29]⟩,
   ⟨2,[0,1,2,3,9,13]⟩,
   ⟨11,[0,1,2,15,22]⟩,
   ⟨2,[0,3,6,31]⟩,
   ⟨5,[0,1,3,5]⟩,
   ⟨37,[0,1,2,3,65]⟩,
   ⟨2,[0,5,11,58]⟩,
   ⟨2,[0,2,929]⟩,
   ⟨2,[0,1,5,302]⟩,
   ⟨2,[0,2,292]⟩,
   ⟨7,[0,1,2,29]⟩,
   ⟨3,[0,2,7,34]⟩,
   ⟨11,[0,1,2,34]⟩,
   ⟨3,[0,1,3,4,16]⟩,
   ⟨5,[0,1,842]⟩,
   ⟨11,[0,2,5,101]⟩,
   ⟨2,[0,11,562]⟩,
   ⟨5,[0,3,888]⟩,
   ⟨3,[0,13,252]⟩,
   ⟨2,[0,5,650]⟩,
   ⟨6,[0,1,11,85]⟩,
   ⟨6,[0,1,4,10,61]⟩,
   ⟨2,[0,1,3,8,23]⟩,
   ⟨3,[0,1,846]⟩,
   ⟨2,[0,3,4,41]⟩,
   ⟨2,[0,51,214]⟩,
   ⟨3,[0,2,138]⟩,
   ⟨5,[0,1,5,572]⟩,
   ⟨7,[0,1,6,7,38]⟩,
   ⟨3,[0,1,3,42]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1249 : Prefix digit 1249 :=
  extend_run done1201 tests1249 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1297 : List Test :=
  [⟨7,[0,1,2,7,75]⟩,
   ⟨10,[0,1,4,6,34]⟩,
   ⟨6,[0,1,291]⟩,
   ⟨3,[0,2,855]⟩,
   ⟨6,[0,1,875]⟩,
   ⟨17,[0,2,976]⟩,
   ⟨7,[0,1,28,33]⟩,
   ⟨10,[0,1,2,9,81]⟩,
   ⟨3,[0,1,6,546]⟩,
   ⟨3,[0,2,751]⟩,
   ⟨2,[0,35,315]⟩,
   ⟨2,[0,1102]⟩,
   ⟨2,[0,2,3,5,16]⟩,
   ⟨2,[0,3,8,306]⟩,
   ⟨3,[0,2,6,59]⟩,
   ⟨11,[0,4,6]⟩,
   ⟨6,[0,1,898]⟩,
   ⟨2,[0,2,44,45]⟩,
   ⟨10,[0,1,4,7,36]⟩,
   ⟨3,[0,2,4,263]⟩,
   ⟨2,[0,56,134]⟩,
   ⟨7,[0,31,362]⟩,
   ⟨2,[0,1,463]⟩,
   ⟨2,[0,1,8,29]⟩,
   ⟨2,[0,10,694]⟩,
   ⟨6,[0,1,914]⟩,
   ⟨2,[0,1,7,205]⟩,
   ⟨7,[0,2,4,7,80]⟩,
   ⟨2,[0,1,10,138]⟩,
   ⟨12,[0,1,2,4,6,15]⟩,
   ⟨2,[0,1,12,393]⟩,
   ⟨2,[0,1,2,4,57]⟩,
   ⟨7,[0,1,4,64]⟩,
   ⟨2,[0,2,37,59]⟩,
   ⟨7,[0,1,2,10]⟩,
   ⟨11,[0,1,2,411]⟩,
   ⟨17,[0,1,3,12,33]⟩,
   ⟨7,[0,2,4,8,74]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨6,[0,1,2,4,227]⟩,
   ⟨3,[0,2,3,33]⟩,
   ⟨3,[0,4,647]⟩,
   ⟨6,[0,1,2,119]⟩,
   ⟨2,[0,1,2,4,32]⟩,
   ⟨2,[0,1134]⟩,
   ⟨3,[0,1,6,7,8]⟩,
   ⟨3,[0,1,3,17,79]⟩,
   ⟨5,[0,3,336]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1297 : Prefix digit 1297 :=
  extend_run done1249 tests1297 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1345 : List Test :=
  [⟨5,[0,1,248]⟩,
   ⟨2,[0,1,18,86]⟩,
   ⟨6,[0,1,4,5]⟩,
   ⟨6,[0,1,4,5,8,9]⟩,
   ⟨2,[0,8,665]⟩,
   ⟨17,[0,1,3,540]⟩,
   ⟨6,[0,1,2,5,50]⟩,
   ⟨19,[0,1,2,454]⟩,
   ⟨5,[0,1,646]⟩,
   ⟨3,[0,3,12,56]⟩,
   ⟨3,[0,1,3,829]⟩,
   ⟨2,[0,1,4,36]⟩,
   ⟨5,[0,1,184]⟩,
   ⟨2,[0,1166]⟩,
   ⟨2,[0,1,978]⟩,
   ⟨11,[0,1,2,71]⟩,
   ⟨3,[0,56,116]⟩,
   ⟨2,[0,45,255]⟩,
   ⟨3,[0,1,5,13,33]⟩,
   ⟨2,[0,2,7,400]⟩,
   ⟨2,[0,1,4,779]⟩,
   ⟨10,[0,1,2,3,18,26]⟩,
   ⟨15,[0,1,531]⟩,
   ⟨2,[0,3,6,11,22]⟩,
   ⟨2,[0,2,4]⟩,
   ⟨5,[0,1262]⟩,
   ⟨2,[0,1,14,478]⟩,
   ⟨2,[0,1,1144]⟩,
   ⟨15,[0,1,3,31]⟩,
   ⟨5,[0,1,4,132]⟩,
   ⟨6,[0,1,17,129]⟩,
   ⟨14,[0,1,55,171]⟩,
   ⟨3,[0,4,6,44]⟩,
   ⟨17,[0,1,2,3,4,7,11]⟩,
   ⟨31,[0,8,856]⟩,
   ⟨3,[0,1,3,7,61]⟩,
   ⟨14,[0,1,3,5,230]⟩,
   ⟨3,[0,1,2,197]⟩,
   ⟨3,[0,1,1010]⟩,
   ⟨2,[0,2,1000]⟩,
   ⟨2,[0,40,307]⟩,
   ⟨11,[0,2,70,93]⟩,
   ⟨3,[0,1026]⟩,
   ⟨2,[0,5,848]⟩,
   ⟨31,[0,1,2,3,31]⟩,
   ⟨3,[0,1,14,510]⟩,
   ⟨7,[0,1,2,4,6,15]⟩,
   ⟨5,[0,5,968]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1345 : Prefix digit 1345 :=
  extend_run done1297 tests1345 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1393 : List Test :=
  [⟨2,[0,3,7,380]⟩,
   ⟨2,[0,11,666]⟩,
   ⟨6,[0,1,3,6,211]⟩,
   ⟨5,[0,1286]⟩,
   ⟨13,[0,1,2,4,32]⟩,
   ⟨3,[0,1,16,488]⟩,
   ⟨3,[0,1,4,337]⟩,
   ⟨3,[0,1,53,215]⟩,
   ⟨2,[0,1,3,155]⟩,
   ⟨3,[0,4,654]⟩,
   ⟨3,[0,1138]⟩,
   ⟨5,[0,1,3,4,8,44]⟩,
   ⟨2,[0,1,1178]⟩,
   ⟨3,[0,1,2,10,20]⟩,
   ⟨2,[0,1227]⟩,
   ⟨2,[0,3,5,497]⟩,
   ⟨3,[0,2,3,8,68]⟩,
   ⟨6,[0,1,2,663]⟩,
   ⟨2,[0,1,4,5]⟩,
   ⟨17,[0,1,2,454]⟩,
   ⟨2,[0,1,3,825]⟩,
   ⟨3,[0,1165]⟩,
   ⟨2,[0,2,3,4,9]⟩,
   ⟨5,[0,1,3,27,35]⟩,
   ⟨5,[0,8,23,123]⟩,
   ⟨2,[0,1,13,639]⟩,
   ⟨31,[0,5,53,83]⟩,
   ⟨6,[0,1,2,3,534]⟩,
   ⟨2,[0,1,2,3,18,26]⟩,
   ⟨6,[0,1,4]⟩,
   ⟨6,[0,1,34,366]⟩,
   ⟨6,[0,1,3,5,473]⟩,
   ⟨2,[0,17,18,71]⟩,
   ⟨14,[0,1,2,3,8,111]⟩,
   ⟨7,[0,1,10,278]⟩,
   ⟨17,[0,2,1161]⟩,
   ⟨5,[0,1,3,4]⟩,
   ⟨2,[0,1,2,4,5,20]⟩,
   ⟨26,[0,1,5,763]⟩,
   ⟨5,[0,1,1143]⟩,
   ⟨5,[0,1,4,11,118]⟩,
   ⟨3,[0,17,372]⟩,
   ⟨11,[0,1,2,3,17]⟩,
   ⟨3,[0,7,785]⟩,
   ⟨5,[0,1,24,40]⟩,
   ⟨5,[0,57,507]⟩,
   ⟨3,[0,1,1233]⟩,
   ⟨3,[0,2,4,11,13]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1393 : Prefix digit 1393 :=
  extend_run done1345 tests1393 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1441 : List Test :=
  [⟨3,[0,5,30,56]⟩,
   ⟨3,[0,3,11,382]⟩,
   ⟨2,[0,1345]⟩,
   ⟨2,[0,1,2,3,18,23]⟩,
   ⟨10,[0,1,3,7,35]⟩,
   ⟨2,[0,1,4,8,205]⟩,
   ⟨2,[0,4,18]⟩,
   ⟨3,[0,1,2,4]⟩,
   ⟨2,[0,3,1154]⟩,
   ⟨7,[0,1,2,1058]⟩,
   ⟨3,[0,7,819]⟩,
   ⟨3,[0,23,359]⟩,
   ⟨6,[0,1,1263]⟩,
   ⟨3,[0,1,2,1074]⟩,
   ⟨7,[0,1,10,518]⟩,
   ⟨3,[0,1,3,20,240]⟩,
   ⟨17,[0,1,807]⟩,
   ⟨6,[0,2,1214]⟩,
   ⟨10,[0,1,8,14,43]⟩,
   ⟨6,[0,1,3,57]⟩,
   ⟨3,[0,1072]⟩,
   ⟨2,[0,1,4,22,156]⟩,
   ⟨5,[0,1,925]⟩,
   ⟨7,[0,2,4,8,11]⟩,
   ⟨3,[0,3,4,739]⟩,
   ⟨2,[0,4,5,250]⟩,
   ⟨3,[0,1,1162]⟩,
   ⟨3,[0,1,4,551]⟩,
   ⟨3,[0,3,915]⟩,
   ⟨3,[0,1,1283]⟩,
   ⟨5,[0,76,548]⟩,
   ⟨11,[0,1371]⟩,
   ⟨7,[0,1,2,20,28]⟩,
   ⟨2,[0,4,5,22]⟩,
   ⟨6,[0,1,2,4,598]⟩,
   ⟨5,[0,86,542]⟩,
   ⟨3,[0,1,1035]⟩,
   ⟨2,[0,1,1224]⟩,
   ⟨3,[0,1,3,5,12]⟩,
   ⟨13,[0,1,2,18,140]⟩,
   ⟨2,[0,1,6,637]⟩,
   ⟨3,[0,1,4,1019]⟩,
   ⟨2,[0,1,1230]⟩,
   ⟨3,[0,3,10,14,38]⟩,
   ⟨2,[0,1,2,11,503]⟩,
   ⟨7,[0,1,2,3,4]⟩,
   ⟨6,[0,1,11,16,23]⟩,
   ⟨3,[0,2,3,4,160]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1441 : Prefix digit 1441 :=
  extend_run done1393 tests1441 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1489 : List Test :=
  [⟨2,[0,3,5,7,35]⟩,
   ⟨2,[0,1,4,672]⟩,
   ⟨7,[0,1,2,16,148]⟩,
   ⟨3,[0,4,53,68]⟩,
   ⟨23,[0,1,4,5,6]⟩,
   ⟨2,[0,10,948]⟩,
   ⟨2,[0,1,48,271]⟩,
   ⟨6,[0,2,7,893]⟩,
   ⟨17,[0,1401]⟩,
   ⟨6,[0,3,4,11,31]⟩,
   ⟨33,[0,1,1313]⟩,
   ⟨2,[0,1,39,414]⟩,
   ⟨7,[0,1,2,4,13]⟩,
   ⟨7,[0,1,5,611]⟩,
   ⟨21,[0,1,2,9,466]⟩,
   ⟨19,[0,1,2,12,50]⟩,
   ⟨17,[0,1,2,4,7,42]⟩,
   ⟨2,[0,1365]⟩,
   ⟨2,[0,1,13,512]⟩,
   ⟨7,[0,1,11,715]⟩,
   ⟨11,[0,2,1294]⟩,
   ⟨2,[0,1,1338]⟩,
   ⟨2,[0,2,4,6,8]⟩,
   ⟨3,[0,2,4,5]⟩,
   ⟨2,[0,1,73,311]⟩,
   ⟨3,[0,2,4,917]⟩,
   ⟨2,[0,1,4,15,234]⟩,
   ⟨2,[0,4,1133]⟩,
   ⟨31,[0,1,4,14]⟩,
   ⟨5,[0,4,6,28,59]⟩,
   ⟨2,[0,1,2,565]⟩,
   ⟨3,[0,2,3,33,62]⟩,
   ⟨2,[0,2,5,8,419]⟩,
   ⟨21,[0,1,4,84]⟩,
   ⟨2,[0,1,1358]⟩,
   ⟨2,[0,1,1035]⟩,
   ⟨7,[0,1,1148]⟩,
   ⟨3,[0,1,2,4,27]⟩,
   ⟨2,[0,114,626]⟩,
   ⟨11,[0,4,8,808]⟩,
   ⟨3,[0,1,1362]⟩,
   ⟨5,[0,1,3,7,18]⟩,
   ⟨5,[0,1,4,363]⟩,
   ⟨7,[0,1,11,406]⟩,
   ⟨3,[0,2,4,13,127]⟩,
   ⟨3,[0,524]⟩,
   ⟨2,[0,146,581]⟩,
   ⟨2,[0,1,2,4,20]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1489 : Prefix digit 1489 :=
  extend_run done1441 tests1489 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1537 : List Test :=
  [⟨2,[0,1,2,4,316]⟩,
   ⟨2,[0,1,4,672]⟩,
   ⟨2,[0,5,1237]⟩,
   ⟨10,[0,1,2,3,4]⟩,
   ⟨5,[0,1,4,5,6]⟩,
   ⟨6,[0,1,2,7,816]⟩,
   ⟨13,[0,2,3,908]⟩,
   ⟨2,[0,2,1325]⟩,
   ⟨3,[0,35,681]⟩,
   ⟨2,[0,1,2,3,5,8,57]⟩,
   ⟨2,[0,4,859]⟩,
   ⟨2,[0,8,83,85]⟩,
   ⟨5,[0,1,129,176]⟩,
   ⟨2,[0,1,7,36,98]⟩,
   ⟨2,[0,2,4,563]⟩,
   ⟨5,[0,165,615]⟩,
   ⟨6,[0,1,3,9,15,34]⟩,
   ⟨2,[0,1,2,5,31,76]⟩,
   ⟨6,[0,1,2,4,21,139]⟩,
   ⟨11,[0,2,4,8,134]⟩,
   ⟨7,[0,1,2,1091]⟩,
   ⟨2,[0,6,1167]⟩,
   ⟨2,[0,1,2,6,7,35]⟩,
   ⟨19,[0,2,16,865]⟩,
   ⟨10,[0,1,986]⟩,
   ⟨3,[0,1,4,1033]⟩,
   ⟨2,[0,11,1067]⟩,
   ⟨2,[0,1,4,28,239]⟩,
   ⟨2,[0,4,1295]⟩,
   ⟨3,[0,1,3,4,118]⟩,
   ⟨2,[0,11,19,435]⟩,
   ⟨3,[0,1,4,20,86]⟩,
   ⟨13,[0,1,4,575]⟩,
   ⟨3,[0,1,21,269]⟩,
   ⟨5,[0,1,3,17,68]⟩,
   ⟨2,[0,1,2,912]⟩,
   ⟨3,[0,1,47,757]⟩,
   ⟨3,[0,1,3,5,6,62]⟩,
   ⟨2,[0,2,44,680]⟩,
   ⟨11,[0,4,631]⟩,
   ⟨2,[0,1439]⟩,
   ⟨3,[0,1342]⟩,
   ⟨2,[0,2,5,11,12,20]⟩,
   ⟨3,[0,2,11,44,45]⟩,
   ⟨3,[0,1,94,616]⟩,
   ⟨12,[0,1,2,4,5,6,11]⟩,
   ⟨5,[0,8,1249]⟩,
   ⟨7,[0,2,4,300]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1537 : Prefix digit 1537 :=
  extend_run done1489 tests1537 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1585 : List Test :=
  [⟨3,[0,2,4,969]⟩,
   ⟨2,[0,1,12,18,267]⟩,
   ⟨3,[0,2,15,550]⟩,
   ⟨3,[0,1,1420]⟩,
   ⟨11,[0,1,2,3,10,80]⟩,
   ⟨2,[0,1,967]⟩,
   ⟨3,[0,3,20,285]⟩,
   ⟨2,[0,248,467]⟩,
   ⟨3,[0,3,1244]⟩,
   ⟨3,[0,1,1427]⟩,
   ⟨2,[0,1,3,22,636]⟩,
   ⟨17,[0,1,2,4,98]⟩,
   ⟨3,[0,3,114,181]⟩,
   ⟨2,[0,1,24,850]⟩,
   ⟨7,[0,2,21,360]⟩,
   ⟨3,[0,3,4,177]⟩,
   ⟨6,[0,1,11,1092]⟩,
   ⟨2,[0,1,2,4,21,139]⟩,
   ⟨5,[0,4,36,673]⟩,
   ⟨7,[0,3,6,1100]⟩,
   ⟨2,[0,4,5,47,68]⟩,
   ⟨2,[0,2,10,1062]⟩,
   ⟨3,[0,1,2,9,630]⟩,
   ⟨13,[0,1,4]⟩,
   ⟨2,[0,1,4,17,24]⟩,
   ⟨6,[0,1,2,7,891]⟩,
   ⟨11,[0,4,6,7,111]⟩,
   ⟨3,[0,2,1307]⟩,
   ⟨5,[0,3,1393]⟩,
   ⟨2,[0,1,2,7,619]⟩,
   ⟨2,[0,2,3,5,13,122]⟩,
   ⟨2,[0,1,1322]⟩,
   ⟨2,[0,95,931]⟩,
   ⟨3,[0,3,4,5,379]⟩,
   ⟨2,[0,1,4,6,930]⟩,
   ⟨2,[0,2,4,1151]⟩,
   ⟨13,[0,2,1431]⟩,
   ⟨2,[0,2,1432]⟩,
   ⟨2,[0,5,1366]⟩,
   ⟨7,[0,1,122,283]⟩,
   ⟨3,[0,1,2,4,19,346]⟩,
   ⟨2,[0,50,984]⟩,
   ⟨33,[0,1,2,3,741]⟩,
   ⟨3,[0,1,3,5,8,89]⟩,
   ⟨2,[0,110,840]⟩,
   ⟨12,[0,1,5,1173]⟩,
   ⟨2,[0,1,4,1305]⟩,
   ⟨5,[0,84,1011]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1585 : Prefix digit 1585 :=
  extend_run done1537 tests1585 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1633 : List Test :=
  [⟨2,[0,1,2,3,906]⟩,
   ⟨7,[0,349,700]⟩,
   ⟨6,[0,1,2,1372]⟩,
   ⟨2,[0,1,2,1376]⟩,
   ⟨17,[0,1,3,67,358]⟩,
   ⟨10,[0,1,4]⟩,
   ⟨3,[0,1472]⟩,
   ⟨5,[0,3,4,8,820]⟩,
   ⟨5,[0,1,4,1192]⟩,
   ⟨5,[0,1,12,1025]⟩,
   ⟨2,[0,1,10,1111]⟩,
   ⟨14,[0,1,2,4,199]⟩,
   ⟨10,[0,1,2,1060]⟩,
   ⟨5,[0,1,23,693]⟩,
   ⟨3,[0,1,7,1187]⟩,
   ⟨3,[0,1497]⟩,
   ⟨3,[0,12,27,399]⟩,
   ⟨19,[0,1,1120]⟩,
   ⟨2,[0,1,4,51,133]⟩,
   ⟨2,[0,5,9,354]⟩,
   ⟨3,[0,1,2,16,983]⟩,
   ⟨7,[0,1,1519]⟩,
   ⟨2,[0,2,4,1036]⟩,
   ⟨2,[0,11,15,752]⟩,
   ⟨2,[0,1,2,3,25,191]⟩,
   ⟨7,[0,1,4,7,453]⟩,
   ⟨13,[0,1,2,1168]⟩,
   ⟨19,[0,1,2,3,4,5,49]⟩,
   ⟨5,[0,1,4,5,1103]⟩,
   ⟨7,[0,4,5,926]⟩,
   ⟨5,[0,24,1273]⟩,
   ⟨5,[0,1,4,17]⟩,
   ⟨2,[0,1,2,1372]⟩,
   ⟨2,[0,9,24,185]⟩,
   ⟨7,[0,2,6,44,484]⟩,
   ⟨2,[0,1,2,4,6,188]⟩,
   ⟨5,[0,4,1454]⟩,
   ⟨5,[0,4,153,654]⟩,
   ⟨3,[0,2,18,1085]⟩,
   ⟨5,[0,1,23,693]⟩,
   ⟨3,[0,2,131,723]⟩,
   ⟨3,[0,21,1190]⟩,
   ⟨2,[0,2,4,162,186]⟩,
   ⟨5,[0,1,93,625]⟩,
   ⟨3,[0,4,51,57]⟩,
   ⟨7,[0,1,22,696]⟩,
   ⟨6,[0,1,3,7,858]⟩,
   ⟨10,[0,1,3,50,401]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1633 : Prefix digit 1633 :=
  extend_run done1585 tests1633 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1681 : List Test :=
  [⟨2,[0,1,15,913]⟩,
   ⟨7,[0,1,84,349]⟩,
   ⟨11,[0,1,2,3,25,191]⟩,
   ⟨2,[0,3,20,1064]⟩,
   ⟨2,[0,156,998]⟩,
   ⟨15,[0,1,2,5,1266]⟩,
   ⟨7,[0,1,20,941]⟩,
   ⟨3,[0,2,18,33,47]⟩,
   ⟨2,[0,2,4,1324]⟩,
   ⟨3,[0,1556]⟩,
   ⟨2,[0,5,1486]⟩,
   ⟨3,[0,2,1242]⟩,
   ⟨2,[0,134,1141]⟩,
   ⟨11,[0,1,2,3,6,698]⟩,
   ⟨3,[0,1,2,4,1203]⟩,
   ⟨5,[0,1,190,947]⟩,
   ⟨3,[0,4]⟩,
   ⟨2,[0,4,5,1268]⟩,
   ⟨5,[0,1,4,17,24,35]⟩,
   ⟨3,[0,2,11,12,275]⟩,
   ⟨3,[0,271,276]⟩,
   ⟨2,[0,12,130,569]⟩,
   ⟨2,[0,1,36,944]⟩,
   ⟨11,[0,7,16,1122]⟩,
   ⟨2,[0,1,2,3,23,822]⟩,
   ⟨2,[0,1,1559]⟩,
   ⟨6,[0,1,3,1436]⟩,
   ⟨17,[0,1,4,1377]⟩,
   ⟨2,[0,1,2,260,405]⟩,
   ⟨3,[0,1,3,1357]⟩,
   ⟨3,[0,1,5,55,837]⟩,
   ⟨5,[0,1,3,4,1172]⟩,
   ⟨3,[0,1,2,6,242]⟩,
   ⟨3,[0,1,8,40,583]⟩,
   ⟨3,[0,2,3,4,11,170]⟩,
   ⟨2,[0,1,574,682]⟩,
   ⟨10,[0,1,2,3,6,7,9,38]⟩,
   ⟨2,[0,1,131,1079]⟩,
   ⟨3,[0,1,555,727]⟩,
   ⟨2,[0,2,3,130,343]⟩,
   ⟨6,[0,1,2,7,23,553]⟩,
   ⟨2,[0,1,16,83,319]⟩,
   ⟨2,[0,4,199]⟩,
   ⟨2,[0,267,1023]⟩,
   ⟨5,[0,1645]⟩,
   ⟨3,[0,1,3,232,677]⟩,
   ⟨5,[0,1,179,952]⟩,
   ⟨2,[0,1,144,1081]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1681 : Prefix digit 1681 :=
  extend_run done1633 tests1681 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1729 : List Test :=
  [⟨5,[0,7,1515]⟩,
   ⟨3,[0,1,2,49,1046]⟩,
   ⟨5,[0,1,3,157,644]⟩,
   ⟨3,[0,1,4,104,125]⟩,
   ⟨11,[0,2,13,1353]⟩,
   ⟨5,[0,1,3,7,10,66]⟩,
   ⟨2,[0,17,1446]⟩,
   ⟨11,[0,1,2,4,7,442]⟩,
   ⟨2,[0,1,17,1311]⟩,
   ⟨11,[0,4,29,866]⟩,
   ⟨21,[0,1,201,726]⟩,
   ⟨17,[0,5,150,918]⟩,
   ⟨3,[0,2,3,4,356]⟩,
   ⟨3,[0,1,1575]⟩,
   ⟨3,[0,477,816]⟩,
   ⟨6,[0,1,2,6,242]⟩,
   ⟨3,[0,1,2,3,74,472]⟩,
   ⟨3,[0,1,4]⟩,
   ⟨2,[0,1,3,4,863]⟩,
   ⟨3,[0,1,4,14,1061]⟩,
   ⟨5,[0,1,18,122,455]⟩,
   ⟨3,[0,23,53,573]⟩,
   ⟨5,[0,1672]⟩,
   ⟨2,[0,22,108,713]⟩,
   ⟨5,[0,5,6,1150]⟩,
   ⟨3,[0,2,5,1387]⟩,
   ⟨2,[0,1,5,9,10,810]⟩,
   ⟨2,[0,4,87,1097]⟩,
   ⟨13,[0,1,6,24,954]⟩,
   ⟨5,[0,1,3,8,1361]⟩,
   ⟨2,[0,1,2,495,665]⟩,
   ⟨5,[0,3,40,1279]⟩,
   ⟨6,[0,4,18,51,111]⟩,
   ⟨11,[0,1,2,4,1443]⟩,
   ⟨6,[0,3,1618]⟩,
   ⟨11,[0,1,22,26,108]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨2,[0,1,2,159,525]⟩,
   ⟨17,[0,1,2,56,274]⟩,
   ⟨6,[0,1,2,9,169,192]⟩,
   ⟨2,[0,1,4,1208]⟩,
   ⟨7,[0,1,196,695]⟩,
   ⟨6,[0,1,4,146,325]⟩,
   ⟨3,[0,1,2,4,5,12,17,63]⟩,
   ⟨2,[0,2,4,110,921]⟩,
   ⟨3,[0,4]⟩,
   ⟨2,[0,1683]⟩,
   ⟨3,[0,8,1505]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1729 : Prefix digit 1729 :=
  extend_run done1681 tests1729 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1777 : List Test :=
  [⟨5,[0,10,51,1128]⟩,
   ⟨2,[0,8,81,1098]⟩,
   ⟨2,[0,1,8,15,1130]⟩,
   ⟨2,[0,1,597,957]⟩,
   ⟨37,[0,1,2,4,23,36]⟩,
   ⟨2,[0,1,4,10,12,41]⟩,
   ⟨19,[0,2,42,1355]⟩,
   ⟨5,[0,1,111,1096]⟩,
   ⟨2,[0,1,140,1201]⟩,
   ⟨19,[0,1,2,3,1409]⟩,
   ⟨17,[0,2,1648]⟩,
   ⟨7,[0,2,3,67,1101]⟩,
   ⟨2,[0,1,180,1251]⟩,
   ⟨2,[0,1,6,1514]⟩,
   ⟨11,[0,2,4,5,6]⟩,
   ⟨11,[0,2,5,1546]⟩,
   ⟨5,[0,4]⟩,
   ⟨17,[0,1,1576]⟩,
   ⟨2,[0,4,38,1314]⟩,
   ⟨2,[0,1,2,500,832]⟩,
   ⟨5,[0,12,16,1301]⟩,
   ⟨11,[0,251,1336]⟩,
   ⟨2,[0,142,172,374]⟩,
   ⟨2,[0,1,1654]⟩,
   ⟨12,[0,1,2,74,1228]⟩,
   ⟨7,[0,7,173,1076]⟩,
   ⟨2,[0,1,2,3,1539]⟩,
   ⟨17,[0,2,10,12,1218]⟩,
   ⟨2,[0,2,3,5,15,1057]⟩,
   ⟨2,[0,1727]⟩,
   ⟨5,[0,3,4,5,1396]⟩,
   ⟨7,[0,3,4,511,576]⟩,
   ⟨3,[0,3,130,1108]⟩,
   ⟨5,[0,12,18,1013]⟩,
   ⟨6,[0,1,2,76,1186]⟩,
   ⟨3,[0,1,12,1544]⟩,
   ⟨2,[0,1,1631]⟩,
   ⟨5,[0,4,96,538]⟩,
   ⟨2,[0,2,4,7,641]⟩,
   ⟨2,[0,2,10,30,423]⟩,
   ⟨6,[0,3,10,1383]⟩,
   ⟨2,[0,3,8,1412]⟩,
   ⟨2,[0,2,7,1571]⟩,
   ⟨2,[0,12,1578]⟩,
   ⟨3,[0,48,1332]⟩,
   ⟨7,[0,2,4,6,20,135]⟩,
   ⟨2,[0,80,1494]⟩,
   ⟨3,[0,93,1389]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1777 : Prefix digit 1777 :=
  extend_run done1729 tests1777 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1825 : List Test :=
  [⟨2,[0,2,3,11,1419]⟩,
   ⟨2,[0,1,1694]⟩,
   ⟨7,[0,2,6,21,1116]⟩,
   ⟨10,[0,1,2,3,50,1014]⟩,
   ⟨12,[0,1,2,3,4,1235]⟩,
   ⟨26,[0,1,4,121,1083]⟩,
   ⟨2,[0,6,10,296,523]⟩,
   ⟨5,[0,20,100,1105]⟩,
   ⟨13,[0,1,2,203,1063]⟩,
   ⟨2,[0,2,3,345,887]⟩,
   ⟨6,[0,2,4,5,1473]⟩,
   ⟨6,[0,4,1434]⟩,
   ⟨3,[0,4,1257]⟩,
   ⟨5,[0,3,24,1500]⟩,
   ⟨3,[0,3,501,1065]⟩,
   ⟨2,[0,22,28,1335]⟩,
   ⟨3,[0,1,2,21,1487]⟩,
   ⟨12,[0,1,2,4,5,22,618]⟩,
   ⟨3,[0,16,34,61,160]⟩,
   ⟨5,[0,1,564,964]⟩,
   ⟨37,[0,1,29,1334]⟩,
   ⟨5,[0,1,7,333,901]⟩,
   ⟨2,[0,2,17,1437]⟩,
   ⟨2,[0,4,11,395]⟩,
   ⟨11,[0,2,1741]⟩,
   ⟨5,[0,5,792,987]⟩,
   ⟨7,[0,179,1512]⟩,
   ⟨3,[0,2,347,1202]⟩,
   ⟨10,[0,1,2,3,4,733]⟩,
   ⟨2,[0,1,3,5,10,17,24,98]⟩,
   ⟨2,[0,1069,1082]⟩,
   ⟨5,[0,1,5,1674]⟩,
   ⟨6,[0,1,202,1452]⟩,
   ⟨2,[0,1,13,1584]⟩,
   ⟨2,[0,2,283,1331]⟩,
   ⟨21,[0,1,1772]⟩,
   ⟨3,[0,1,84,1455]⟩,
   ⟨2,[0,2,4,289]⟩,
   ⟨3,[0,3,1670]⟩,
   ⟨5,[0,1,9,66,1255]⟩,
   ⟨3,[0,1769]⟩,
   ⟨2,[0,4,1323]⟩,
   ⟨3,[0,1,3,487,769]⟩,
   ⟨7,[0,1,9,179,852]⟩,
   ⟨2,[0,15,1653]⟩,
   ⟨15,[0,1,3,32,963]⟩,
   ⟨2,[0,1,69,90,904]⟩,
   ⟨2,[0,2,5,49,58,732]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1825 : Prefix digit 1825 :=
  extend_run done1777 tests1825 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1873 : List Test :=
  [⟨17,[0,1,2,8,1491]⟩,
   ⟨3,[0,7,15,1511]⟩,
   ⟨10,[0,1,2,1754]⟩,
   ⟨2,[0,1,1793]⟩,
   ⟨2,[0,5,1738]⟩,
   ⟨3,[0,2,747,1250]⟩,
   ⟨23,[0,1,2,3,5,20]⟩,
   ⟨6,[0,1,2,4,47,737]⟩,
   ⟨11,[0,1,2,8,1595]⟩,
   ⟨3,[0,11,25,1471]⟩,
   ⟨3,[0,2,16,1538]⟩,
   ⟨3,[0,1,4,5,30,31,47]⟩,
   ⟨3,[0,1,3,14,1621]⟩,
   ⟨3,[0,26,1630]⟩,
   ⟨3,[0,1,9,1682]⟩,
   ⟨3,[0,1,5,155,223,250]⟩,
   ⟨2,[0,1,1801]⟩,
   ⟨2,[0,1,38,1633]⟩,
   ⟨3,[0,7,443,1193]⟩,
   ⟨2,[0,5,6,339,1124]⟩,
   ⟨2,[0,16,62,165,592]⟩,
   ⟨3,[0,1,4,5,20,122]⟩,
   ⟨5,[0,20,1744]⟩,
   ⟨2,[0,1,1810]⟩,
   ⟨2,[0,2,1795]⟩,
   ⟨3,[0,1,4,232,1465]⟩,
   ⟨2,[0,1,105,361,919]⟩,
   ⟨14,[0,1,843,1087]⟩,
   ⟨11,[0,1,2,5,1601]⟩,
   ⟨13,[0,234,1650]⟩,
   ⟨3,[0,2,33,1498]⟩,
   ⟨5,[0,244,1656]⟩,
   ⟨3,[0,1,6,1786]⟩,
   ⟨2,[0,37,1722]⟩,
   ⟨2,[0,1,4,6,19,25,1007]⟩,
   ⟨5,[0,1,8,40,1535]⟩,
   ⟨3,[0,1,2,5,9,68,128,167]⟩,
   ⟨3,[0,1,4,116,1517]⟩,
   ⟨2,[0,1855]⟩,
   ⟨3,[0,4,39,55,1015]⟩,
   ⟨2,[0,1,2,9,13,196,982]⟩,
   ⟨6,[0,1,3,1798]⟩,
   ⟨19,[0,1,2,4,1749]⟩,
   ⟨3,[0,67,1643]⟩,
   ⟨3,[0,1,2,3,14,76,781]⟩,
   ⟨5,[0,4,6,1663]⟩,
   ⟨2,[0,1,2,1016,1142]⟩,
   ⟨6,[0,1,2,384,1475]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1873 : Prefix digit 1873 :=
  extend_run done1825 tests1873 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1921 : List Test :=
  [⟨2,[0,345,470,990]⟩,
   ⟨2,[0,1,3,348,1449]⟩,
   ⟨2,[0,1,2,44,1692]⟩,
   ⟨3,[0,1,685,1585]⟩,
   ⟨2,[0,5,105,1628]⟩,
   ⟨3,[0,1,3,4]⟩,
   ⟨13,[0,1,2,44,1422]⟩,
   ⟨2,[0,1,5,11,27,1530]⟩,
   ⟨12,[0,1,2,7,8,620,719]⟩,
   ⟨6,[0,1,4,8,23,123,1027]⟩,
   ⟨2,[0,1,3,13,653,818]⟩,
   ⟨2,[0,3,1837]⟩,
   ⟨3,[0,4,57,112]⟩,
   ⟨2,[0,1866]⟩,
   ⟨2,[0,21,71,146,1089]⟩,
   ⟨7,[0,1,2,1844]⟩,
   ⟨2,[0,1,3,198,1509]⟩,
   ⟨3,[0,7,172,176,857]⟩,
   ⟨2,[0,16,17,79,1460]⟩,
   ⟨13,[0,2,54,358,1265]⟩,
   ⟨2,[0,3,8,262,1397]⟩,
   ⟨11,[0,1,2,1003,1212]⟩,
   ⟨2,[0,1,13,1812]⟩,
   ⟨2,[0,1104,1593]⟩,
   ⟨14,[0,1,5,8,14,1615]⟩,
   ⟨2,[0,11,1845]⟩,
   ⟨3,[0,1,12,100,1597]⟩,
   ⟨2,[0,4,6,544]⟩,
   ⟨2,[0,2,3,1807]⟩,
   ⟨3,[0,4,1817]⟩,
   ⟨2,[0,2,19,35,86,1254]⟩,
   ⟨2,[0,1,2,12,120,1557]⟩,
   ⟨3,[0,1,7,1042,1359]⟩,
   ⟨5,[0,3,5,12,989,1084]⟩,
   ⟨2,[0,1,24,1820]⟩,
   ⟨2,[0,18,489,1583]⟩,
   ⟨3,[0,1,2,1857]⟩,
   ⟨7,[0,1,2,1851]⟩,
   ⟨19,[0,1,2,4,606]⟩,
   ⟨2,[0,1,1899]⟩,
   ⟨2,[0,4,1877]⟩,
   ⟨2,[0,1,10,17,1799]⟩,
   ⟨7,[0,1,12,1047,1297]⟩,
   ⟨11,[0,1,3,4,26,46]⟩,
   ⟨2,[0,1,2,890,1542]⟩,
   ⟨3,[0,2,7,9,33,47,806]⟩,
   ⟨2,[0,7,37,1809]⟩,
   ⟨5,[0,32,34,265,1495]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1921 : Prefix digit 1921 :=
  extend_run done1873 tests1921 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1969 : List Test :=
  [⟨7,[0,1,2,18,994,1259]⟩,
   ⟨2,[0,1,1903]⟩,
   ⟨5,[0,1,4,6,1012,1448]⟩,
   ⟨10,[0,1,4,53,988,1225]⟩,
   ⟨7,[0,1,1920]⟩,
   ⟨14,[0,1,2,20,799,1513]⟩,
   ⟨7,[0,1,2,1107,1708]⟩,
   ⟨10,[0,1,3,35,692,1565]⟩,
   ⟨2,[0,1,3,1883]⟩,
   ⟨10,[0,1,2,1917]⟩,
   ⟨6,[0,3,1052,1768]⟩,
   ⟨2,[0,1,113,273,1719]⟩,
   ⟨2,[0,1,2,102,481,1599]⟩,
   ⟨17,[0,1,2,32,266,471,892]⟩,
   ⟨14,[0,1,2,7,445,1435]⟩,
   ⟨2,[0,1,851,1813]⟩,
   ⟨2,[0,1,3,156,1028,1398]⟩,
   ⟨2,[0,1,4,1905]⟩,
   ⟨11,[0,1,2,955,1751]⟩,
   ⟨3,[0,6,894,1747]⟩,
   ⟨2,[0,1,99,1865]⟩,
   ⟨2,[0,2,9,1907]⟩,
   ⟨3,[0,7,15,1293,1406]⟩,
   ⟨2,[0,1,2,3,59,340,415]⟩,
   ⟨2,[0,3,9,1912]⟩,
   ⟨3,[0,2,3,1245,1704]⟩,
   ⟨3,[0,1,2,11,60,1022,1385]⟩,
   ⟨2,[0,1,11,16,1886]⟩,
   ⟨3,[0,1,4,5,28,1869]⟩,
   ⟨2,[0,1,1927]⟩,
   ⟨5,[0,1,1929]⟩,
   ⟨5,[0,80,1915]⟩,
   ⟨5,[0,5,1413,1732]⟩,
   ⟨2,[0,1,643,1868]⟩,
   ⟨2,[0,1,762,1170,1430]⟩,
   ⟨2,[0,4,9,167,1841]⟩,
   ⟨3,[0,1,3,1935]⟩,
   ⟨2,[0,2,1940]⟩,
   ⟨10,[0,1,19,21,30,950,1261]⟩,
   ⟨2,[0,1948]⟩,
   ⟨3,[0,1,3,7,27,403,1661]⟩,
   ⟨5,[0,1,13,105,1045,1428]⟩,
   ⟨2,[0,5,17,817,1792]⟩,
   ⟨3,[0,1,3,8,187,1157,1466]⟩,
   ⟨2,[0,45,1925]⟩,
   ⟨3,[0,3,1231,1709]⟩,
   ⟨3,[0,1,41,821,1828]⟩,
   ⟨2,[0,1,3,4,44,682,1750]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1969 : Prefix digit 1969 :=
  extend_run done1921 tests1969 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2017 : List Test :=
  [⟨3,[0,2,4,1938]⟩,
   ⟨6,[0,2,5,10,26,1889]⟩,
   ⟨2,[0,4,42,1906]⟩,
   ⟨3,[0,1586,1758]⟩,
   ⟨2,[0,1,1591,1759]⟩,
   ⟨3,[0,32,594,940,1529]⟩,
   ⟨2,[0,35,1945]⟩,
   ⟨3,[0,9,1943]⟩,
   ⟨3,[0,2,8,9,32,37,608,1483]⟩,
   ⟨2,[0,1,1972]⟩,
   ⟨2,[0,1,1961]⟩,
   ⟨23,[0,2,7,766,1901]⟩,
   ⟨2,[0,1978]⟩,
   ⟨2,[0,3,7,1269,1854]⟩,
   ⟨5,[0,1,3,58,1928]⟩,
   ⟨3,[0,2,1117,1246,1272]⟩,
   ⟨5,[0,33,744,775,1771]⟩,
   ⟨5,[0,10,38,767,1876]⟩,
   ⟨3,[0,671,1924]⟩,
   ⟨3,[0,5,6,1956]⟩,
   ⟨5,[0,8,895,1360,1660]⟩,
   ⟨2,[0,2,5,1973]⟩,
   ⟨2,[0,2,1706,1819]⟩,
   ⟨2,[0,2,4,16,1558,1775]⟩,
   ⟨5,[0,1,26,34,447,975,1540]⟩,
   ⟨2,[0,1,2,32,1957]⟩,
   ⟨11,[0,32,1210,1896]⟩,
   ⟨2,[0,2,4,32,585,688,1742]⟩,
   ⟨6,[0,5,6,7,52,244,1861]⟩,
   ⟨13,[0,2,836,1306,1787]⟩,
   ⟨3,[0,1991]⟩,
   ⟨2,[0,2,13,1021,1290,1701]⟩,
   ⟨3,[0,1,5,11,16,1506,1707]⟩,
   ⟨5,[0,1,32,1695,1816]⟩,
   ⟨10,[0,1,1822,1843]⟩,
   ⟨15,[0,1,210,568,1034,1731]⟩,
   ⟨6,[0,1,2,7,41,756,1110,1671]⟩,
   ⟨6,[0,1,2,4,514,1954]⟩,
   ⟨2,[0,4,452,1975]⟩,
   ⟨17,[0,1,2,3,4,75,1712,1729]⟩,
   ⟨2,[0,2,3,26,1987]⟩,
   ⟨5,[0,1,5,42,1790,1834]⟩,
   ⟨7,[0,1,8,28,89,1247,1890]⟩,
   ⟨6,[0,1,2,9,77,760,876,1872]⟩,
   ⟨6,[0,1,2,1020,1260,1341,1651]⟩,
   ⟨3,[0,1,1206,1375,1937]⟩,
   ⟨11,[0,1,2,3,317,342,879,1863]⟩,
   ⟨5,[0,1,4,5,1884,1910]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2017 : Prefix digit 2017 :=
  extend_run done1969 tests2017 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2041 : List Test :=
  [⟨6,[0,3,4,7,1054,1195,1524,1634]⟩,
   ⟨6,[0,1,20,41,794,1282,1922]⟩,
   ⟨14,[0,1,2,11,482,934,1068,1894]⟩,
   ⟨2,[0,5,1006,1462,1946]⟩,
   ⟨5,[0,11,632,1700,1958]⟩,
   ⟨6,[0,1,2,813,2010]⟩,
   ⟨2,[0,2,3,11,43,1581,1980]⟩,
   ⟨10,[0,1,2,88,1659,1676,1853]⟩,
   ⟨7,[0,1,2021]⟩,
   ⟨2,[0,1,2,48,1522,1736,1891]⟩,
   ⟨2,[0,1,2,11,1791,1997]⟩,
   ⟨3,[0,1,20,1823,2001]⟩,
   ⟨2,[0,4,1411,1735,1963]⟩,
   ⟨2,[0,2,802,1761,1999]⟩,
   ⟨14,[0,1,2,7,24,32,1824,1976]⟩,
   ⟨11,[0,1,3,8,18,23,96,123,773,1240,1932]⟩,
   ⟨3,[0,1298,1942,1951]⟩,
   ⟨7,[0,2,3,150,1921,1979]⟩,
   ⟨6,[0,1,2,21,1827,1849,1941]⟩,
   ⟨2,[0,1,4,65,155,270,707,2015]⟩,
   ⟨2,[0,2,6,8,16,18,2034]⟩,
   ⟨13,[0,1,15,23,2037]⟩,
   ⟨2,[0,1,9,171,1821,1955,2004]⟩,
   ⟨3,[0,2,3,797,1602,1753,2025]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2041 : Prefix digit 2041 :=
  extend_run done2017 tests2041 (by decide +kernel)

def atIndex (i : ℕ) : ℕ := if i < 2041 then digit i else 2

theorem atIndex_prime (i : ℕ) : (atIndex i).Prime := by
  unfold atIndex
  split_ifs with h
  · exact done2041 i h
  exact Nat.prime_two

end A162657.Eleven.JointPrimes

/-!
# Index map for DoublePrimes

The local numbering is used by the packed multipliers. Primality
follows from the common table for every index.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.DoublePrimes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private def block (j : ℕ) : ℕ × ℕ :=
  if j < 6 then
    if j < 3 then
      if j < 1 then
        (13,0x3ac9d68eb675c3ae9d78ebe7603b09d88ec67643b29d98ece7683b49da8ed676c3b69db8ede7703b89dc8ee67743ba9dd8eee7783bc9de8ef677c3be9df8efe7803c09e08f067843c29e18f0e7883c49e28f1678c3c69e38f1e7903c89e48f267943ca9e58f2e7983cc9e68f3679c3ce9e78f3e7a03d09e88f467a43d29e98f4e7a83d49ea8f567ac3d69eb8f5e7b03d89ec8f667b43da9ed8f6e7b83dc9ee8f767bc3de9ef8f7e7c03e09f08f867c43e29f18f8e7c83e49f28f967cc3e69f38f9e7d03e89f48fa67d43ea9f58fae7d83ec9f68fb67dc3ee9f78fbe7e03f09f88fc67e43f29f98fce7e83f49fa8fd67ec3f69fb8fde7f03f89fc8fe67f43fa9fd8fee7f8)
      else
        if j < 2 then
          (13,0x35c9ae8d766bc35e9af8d7e6c03609b08d866c43629b18d8e6c83649b28d966cc3669b38d9e6d03689b48da66d436a9b58dae6d836c9b68db66dc36e9b78dbe6e03709b88dc66e43729b98dce6e83749ba8dd66ec3769bb8dde6f03789bc8de66f437a9bd8dee6f837c9be8df66fc37e9bf8dfe7003809c08e067043829c18e0e7083849c28e1670c3869c38e1e7103889c48e2671438a9c58e2e71838c9c68e3671c38e9c78e3e7203909c88e467243929c98e4e7283949ca8e5672c3969cb8e5e7303989cc8e6673439a9cd8e6e73839c9ce8e7673c39e9cf8e7e7403a09d08e867443a29d18e8e7483a49d28e9674c3a69d38e9e7503a89d48ea67543aa9d58eae758)
        else
          (13,0x30c9868c3661c30e9878c3e6203109888c466243129898c4e62831498a8c5662c31698b8c5e63031898c8c6663431a98d8c6e63831c98e8c7663c31e98f8c7e6403209908c866443229918c8e6483249928c9664c3269938c9e6503289948ca665432a9958cae65832c9968cb665c32e9978cbe6603309988cc66643329998cce66833499a8cd666c33699b8cde67033899c8ce667433a99d8cee67833c99e8cf667c33e99f8cfe6803409a08d066843429a18d0e6883449a28d1668c3469a38d1e6903489a48d2669434a9a58d2e69834c9a68d3669c34e9a78d3e6a03509a88d466a43529a98d4e6a83549aa8d566ac3569ab8d5e6b03589ac8d666b435a9ad8d6e6b8)
    else
      if j < 4 then
        (13,0x2bc95e8af657c2be95f8afe5802c09608b065842c29618b0e5882c49628b1658c2c69638b1e5902c89648b265942ca9658b2e5982cc9668b3659c2ce9678b3e5a02d09688b465a42d29698b4e5a82d496a8b565ac2d696b8b5e5b02d896c8b665b42da96d8b6e5b82dc96e8b765bc2de96f8b7e5c02e09708b865c42e29718b8e5c82e49728b965cc2e69738b9e5d02e89748ba65d42ea9758bae5d82ec9768bb65dc2ee9778bbe5e02f09788bc65e42f29798bce5e82f497a8bd65ec2f697b8bde5f02f897c8be65f42fa97d8bee5f82fc97e8bf65fc2fe97f8bfe6003009808c066043029818c0e6083049828c1660c3069838c1e6103089848c2661430a9858c2e618)
      else
        if j < 5 then
          (13,0x26c93689b64dc26e93789be4e027093889c64e427293989ce4e827493a89d64ec27693b89de4f027893c89e64f427a93d89ee4f827c93e89f64fc27e93f89fe5002809408a065042829418a0e5082849428a1650c2869438a1e5102889448a2651428a9458a2e51828c9468a3651c28e9478a3e5202909488a465242929498a4e52829494a8a5652c29694b8a5e53029894c8a6653429a94d8a6e53829c94e8a7653c29e94f8a7e5402a09508a865442a29518a8e5482a49528a9654c2a69538a9e5502a89548aa65542aa9558aae5582ac9568ab655c2ae9578abe5602b09588ac65642b29598ace5682b495a8ad656c2b695b8ade5702b895c8ae65742ba95d8aee578)
        else
          (13,0x21c90e887643c21e90f887e4402209108886444222911888e448224912889644c226913889e45022891488a645422a91588ae45822c91688b645c22e91788be46023091888c646423291988ce46823491a88d646c23691b88de47023891c88e647423a91d88ee47823c91e88f647c23e91f88fe4802409208906484242921890e488244922891648c246923891e490248924892649424a925892e49824c926893649c24e927893e4a025092889464a4252929894e4a825492a89564ac25692b895e4b025892c89664b425a92d896e4b825c92e89764bc25e92f897e4c026093089864c4262931898e4c826493289964cc266933899e4d026893489a64d426a93589ae4d8)
  else
    if j < 9 then
      if j < 7 then
        (13,0x1cc8e6873639c1ce8e7873e3a01d08e887463a41d28e9874e3a81d48ea87563ac1d68eb875e3b01d88ec87663b41da8ed876e3b81dc8ee87763bc1de8ef877e3c01e08f087863c41e28f1878e3c81e48f287963cc1e68f3879e3d01e88f487a63d41ea8f587ae3d81ec8f687b63dc1ee8f787be3e01f08f887c63e41f28f987ce3e81f48fa87d63ec1f68fb87de3f01f88fc87e63f41fa8fd87ee3f81fc8fe87f63fc1fe8ff87fe4002009008806404202901880e408204902881640c206903881e410208904882641420a905882e41820c906883641c20e907883e4202109088846424212909884e42821490a885642c21690b885e43021890c886643421a90d886e438)
      else
        if j < 8 then
          (13,0x17c8be85f62fc17e8bf85fe3001808c086063041828c1860e3081848c2861630c1868c3861e3101888c4862631418a8c5862e31818c8c6863631c18e8c7863e3201908c886463241928c9864e3281948ca865632c1968cb865e3301988cc866633419a8cd866e33819c8ce867633c19e8cf867e3401a08d086863441a28d1868e3481a48d2869634c1a68d3869e3501a88d486a63541aa8d586ae3581ac8d686b635c1ae8d786be3601b08d886c63641b28d986ce3681b48da86d636c1b68db86de3701b88dc86e63741ba8dd86ee3781bc8de86f637c1be8df86fe3801c08e087063841c28e1870e3881c48e2871638c1c68e3871e3901c88e487263941ca8e5872e398)
        else
          (13,0x12c89684b625c12e89784be26013089884c626413289984ce26813489a84d626c13689b84de27013889c84e627413a89d84ee27813c89e84f627c13e89f84fe2801408a085062841428a1850e2881448a2851628c1468a3851e2901488a4852629414a8a5852e29814c8a6853629c14e8a7853e2a01508a885462a41528a9854e2a81548aa85562ac1568ab855e2b01588ac85662b415a8ad856e2b815c8ae85762bc15e8af857e2c01608b085862c41628b1858e2c81648b285962cc1668b3859e2d01688b485a62d416a8b585ae2d816c8b685b62dc16e8b785be2e01708b885c62e41728b985ce2e81748ba85d62ec1768bb85de2f01788bc85e62f417a8bd85ee2f8)
    else
      if j < 11 then
        if j < 10 then
          (13,0xdc86e83761bc0de86f837e1c00e087083861c40e2871838e1c80e487283961cc0e6873839e1d00e887483a61d40ea87583ae1d80ec87683b61dc0ee87783be1e00f087883c61e40f287983ce1e80f487a83d61ec0f687b83de1f00f887c83e61f40fa87d83ee1f80fc87e83f61fc0fe87f83fe2001008808406204102881840e208104882841620c106883841e210108884842621410a885842e21810c886843621c10e887843e2201108888446224112889844e22811488a845622c11688b845e23011888c846623411a88d846e23811c88e847623c11e88f847e2401208908486244122891848e248124892849624c126893849e25012889484a625412a89584ae258)
        else
          (13,0x8c846823611c08e847823e1200908488246124092849824e12809484a825612c09684b825e13009884c826613409a84d826e13809c84e827613c09e84f827e1400a085082861440a2851828e1480a4852829614c0a6853829e1500a885482a61540aa85582ae1580ac85682b615c0ae85782be1600b085882c61640b285982ce1680b485a82d616c0b685b82de1700b885c82e61740ba85d82ee1780bc85e82f617c0be85f82fe1800c086083061840c2861830e1880c4862831618c0c6863831e1900c886483261940ca865832e1980cc866833619c0ce867833e1a00d086883461a40d2869834e1a80d486a83561ac0d686b835e1b00d886c83661b40da86d836e1b8)
      else
        if j < 12 then
          (13,0x3a81d80ee07803c81e80f607c03e81f80fe0800408208106084042821810e088044822811608c046823811e090048824812609404a825812e09804c826813609c04e827813e0a0051028c1480a5053029c1500a905502ac1580ad05702bc1600b105902cc1680b505b02dc1700b905d02ec1780bd05f02fc1800c1061030c1880c5063031c1920ca065833019a0ce06783441a40d306a03541ac0d706c03641b40db06e03741bc0df07003841c40e307203941cc0e707403a41d40eb07603b41dc0ef07803c41e40f307a03d41ec0f707c03e41f40fb07e03f41fc0ff0800404204103082041420c107084042421410b086043421c10f088844822611408a845822e118)
        else
          (13,0x8008006004002801800e008004802801600c006803801e010008804802601400a805802e01800c806803601c00e807803e0200108088046024012809804e02801480a805602c01680b805e03001880c806603401a80d806e03801c80e807603c01e80f807e0400208108086044022811808e048024812809604c026813809e05002881480a605402a81580ae05802c81680b605c02e81780be06003081880c606403281980ce06803481a80d606c03681b80de07003881c80e6074)

private def offset (i : ℕ) : ℕ :=
  let p := block (i/160)
  (p.2 >>> (p.1 * (i%160))) % 2^p.1

def atIndex (i : ℕ) : ℕ := JointPrimes.atIndex (offset i)

theorem atIndex_prime (i : ℕ) : (atIndex i).Prime :=
  JointPrimes.atIndex_prime _

end A162657.Eleven.DoublePrimes

/-!
# Verification of simultaneous shift certificates

The high levels can have billions of terms. All divisibility checks
use repeated squaring with a fixed modulus, inside the kernel.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.Double
open Finset ArithmeticFunction

structure Aux where
  m : ℕ
  w : ℕ

/-- A digit carries a 12-bit prime index and a 9-bit exponent. -/
def unpack : ℕ → ℕ → Aux
  | 0, _ => ⟨1,1⟩
  | k+1, y =>
    if y = 0 then ⟨1,1⟩ else
    let v := unpack k (y >>> 21)
    let p := DoublePrimes.atIndex (y%4096)
    let e := (y >>> 12)%512
    if Nat.Coprime (p^e) v.m then
      ⟨p^e*v.m,((p^(e+1)-1)/(p-1))*v.w⟩
    else v

theorem sound (k y : ℕ) :
    0 < (unpack k y).m ∧ sigma 1 (unpack k y).m = (unpack k y).w := by
  have base : 0 < (1:ℕ) ∧ sigma 1 1 = 1 := ⟨one_pos,isMultiplicative_sigma.map_one⟩
  induction k generalizing y with
  | zero => exact base
  | succ k ih =>
    rw [unpack]
    dsimp only
    split_ifs with hz h
    · exact base
    · obtain ⟨hm,hw⟩ := ih (y >>> 21)
      have hp := DoublePrimes.atIndex_prime (y%4096)
      exact ⟨mul_pos (pow_pos hp.pos _) hm,by
        dsimp only
        rw [isMultiplicative_sigma.map_mul_of_coprime h,sigma_one_apply_prime_pow hp,
          Nat.geomSum_eq hp.two_le,hw]⟩
    · exact ih _


def Valid (q k g s y : ℕ) : Prop :=
  let z := unpack 512 y
  let W := ((11^g-1)/10)*z.w
  Nat.Coprime (11*q) z.m ∧ 11^s*q ∣ W ∧ Nat.Coprime (11*q) (W/(11^s*q)) ∧
    hit z.m W q k

instance (q k g s y : ℕ) : Decidable (Valid q k g s y) := by unfold Valid; infer_instance

theorem valid_offer {q k g s y : ℕ} (hq : Nat.Prime q) (h : Valid q k g s y) :
    Offer q k g s := by
  let z := unpack 512 y
  let W := ((11^g-1)/10)*z.w
  have hz : 0 < z.m ∧ sigma 1 z.m = z.w := sound _ _
  have eq : (∑ i ∈ range g,(11:ℕ)^i)*sigma 1 z.m = W := by
    rw [hz.2,Nat.geomSum_eq (show 2 ≤ 11 by decide)]
  obtain ⟨cz,hd,cw,hp⟩ := h
  exact ⟨z.m,W/(11^s*q),hz.1,cz,eq.trans (Nat.mul_div_cancel' hd).symm,cw,
    by rw [eq]; exact (hit_iff hq).mp hp⟩

/-- Low levels use the same shift of length 28. -/
def Low (q k y : ℕ) : Prop :=
  let t := y%32
  t ≤ 28 ∧ Count q k t ∧ Valid q k 28 (28-t) (y/32)

instance (q k y : ℕ) : Decidable (Low q k y) := by unfold Low; infer_instance

theorem low_use {q k y a b : ℕ} (hq : q.Prime) (hne : 11 ≠ q) (hy : Low q k y)
    (hx : 28 ∣ a+1) (hk : k ∣ b+2) (atY : AtLevel q (b+2) (y%32))
    (ok : (¬q ∣ ∑ i ∈ range (a+28+1),(11:ℕ)^i) ∨
      (q ∣ (∑ i ∈ range 28,(11:ℕ)^i) ∧ ¬q ∣ a+28+1)) :
    Realized (11^a*q^b) := by
  obtain ⟨ht,_,hv⟩ := hy
  refine use_offer hq hne (valid_offer hq hv) atY hk ?_ ?_
  · rw [Nat.sub_add_cancel ht]; omega
  · rwa [Nat.sub_add_cancel ht]

structure Final where
  s : ℕ
  d : ℕ
  lo : ℕ
  hi : ℕ

def Final.ValidPair (q k : ℕ) (f : Final) : Prop :=
  Valid q k 1 f.s f.lo ∧ Valid q k 1 (f.s+f.d) f.hi ∧ ¬q ∣ (11^f.d-1)/10

instance (q k : ℕ) (f : Final) : Decidable (f.ValidPair q k) := by
  unfold Final.ValidPair; infer_instance

def Series (q : ℕ) (f : Final) : ℕ → List ℕ → Prop
  | k, [] => f.ValidPair q k
  | k, y::ys => (0 < y%32 ∧ Low q k y) ∧ Series q f (k*11) ys

instance seriesDec (q : ℕ) (f : Final) (k : ℕ) (l : List ℕ) : Decidable (Series q f k l) :=
  match l with
  | [] => inferInstanceAs (Decidable (f.ValidPair q k))
  | y :: ys =>
    letI := seriesDec q f (k*11) ys
    inferInstanceAs (Decidable ((0 < y%32 ∧ Low q k y) ∧ Series q f (k*11) ys))

theorem series_use {q a b k : ℕ} {f : Final} {l : List ℕ}
    (hq : q.Prime) (hne : 11 ≠ q) (hx : 28 ∣ a+1)
    (ok : ¬q ∣ ∑ i ∈ range (a+28+1),(11:ℕ)^i)
    (hs : Series q f k l) (hk : k ∣ b+2) : Realized (11^a*q^b) := by
  induction l generalizing k with
  | nil =>
    rw [Series] at hs
    obtain ⟨h1,h2,h3⟩ := hs
    apply use_either hq hne (valid_offer hq h1) (valid_offer hq h2) _ hk
    rwa [Nat.geomSum_eq (show 2 ≤ 11 by decide)]
  | cons y ys ih =>
    rw [Series] at hs
    obtain ⟨⟨ht,hy⟩,rest⟩ := hs
    by_cases more : k*11 ∣ b+2
    · exact ih rest more
    exact low_use hq hne hy hx hk (level_of_end hq hy.2.1 ht hk more) (.inl ok)

structure Entry where
  q : ℕ
  d : ℕ
  start : ℕ
  levels : List ℕ
  last : Final

def Start (q d z : ℕ) : Prop :=
  0 < d ∧ 11 ∣ ((q^2)^d-1)/(q^2-1) ∧
  (∀ i : Fin d, i.val ≠ 0 → ¬11 ∣ ((q^2)^i.val-1)/(q^2-1)) ∧ Low q 2 z

instance (q d z : ℕ) : Decidable (Start q d z) := by unfold Start; infer_instance

theorem start_use {q d z a b : ℕ} (hq : q.Prime) (hne : 11 ≠ q) (hs : Start q d z)
    (hx : 28 ∣ a+1) (he : 2 ∣ b+2) (less : ¬2*d ∣ b+2)
    (ok : (¬q ∣ ∑ i ∈ range (a+28+1),(11:ℕ)^i) ∨
      (q ∣ (∑ i ∈ range 28,(11:ℕ)^i) ∧ ¬q ∣ a+28+1)) :
    Realized (11^a*q^b) := by
  obtain ⟨hd,hdiv,hmin,hy⟩ := hs
  have small : ¬d ∣ (b+2)/2 := fun h =>
    less ((mul_dvd_mul (dvd_refl 2) h).trans (dvd_of_eq (Nat.mul_div_cancel' he)))
  have hp : 2 ≤ q^2 := by have := hq.two_le; nlinarith
  exact low_use hq hne hy hx he
    (level_of_count hq hy.2.1 he (no_early hp hd hdiv hmin _ small)) ok

def Entry.Correct (e : Entry) : Prop :=
  (¬ e.q ∣ (11^28-1)/10) ∧ Start e.q e.d e.start ∧
    Series e.q e.last (2*e.d) e.levels

instance (e : Entry) : Decidable e.Correct := by unfold Entry.Correct; infer_instance

theorem entry_use (e : Entry) (he : e.Correct) (hq : e.q.Prime) (gt : 11 < e.q)
    (a b : ℕ) (dv : 28 ∣ a+1) (hx : e.q ∣ ∑ i ∈ range (a+1),(11:ℕ)^i)
    (even : 2 ∣ b+2) : Realized (11^a*e.q^b) := by
  by_contra bad
  obtain ⟨h28,hst,hser⟩ := he
  have ok := break_cross (s:=28) hx (by
    rw [Nat.geomSum_eq (show 2 ≤ 11 by decide)]; exact h28)
  by_cases more : 2*e.d ∣ b+2
  · exact bad (series_use hq gt.ne dv ok hser more)
  · exact bad (start_use hq gt.ne hst dv even more (.inl ok))

end A162657.Eleven.Double

/-!
# Removing 23 exceptional primes from the two-prime problem

For each prime, two shifts cover the final divisibility condition on b+2.
The preceding cases use small modifications of the index-11
multiperfect number from A. Flammenkamp's table, entry 5931.
All prime, valuation, divisibility, and coverage tests run in the kernel.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
See https://wwwhomes.uni-bielefeld.de/achim/mpn.html.
-/

namespace A162657.Eleven.Double

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def pieces0 : List Entry :=
  [⟨2221,11,(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
   [],
   ⟨9,5,0x102f00818004118020e401094008500042980215a010ca008798044000220e01144008af8045ac022e601181008c700468002370011ba008e180480c0246c0127200942804ad40256c012c90097f004c08026b201374009d9004f0c027e00142400a2e0051dc0291c014fc00a8a00545802a4e0155400aab0055b402ae00158500acc80568402b58015ca00af48057d402bfa0160e00b218059c802d18016a400b55005ae002d8a016da00b73005be802e060172300b9f005d2802e9e0175600bca805e6802f44017ae00bd8005edc02f70017bb00bdf805f1002f8a017c600be7005f3c02fa4017d300bea009f5402fac027d700bec805f6c02fb8017dd00bef805f8008fc2017e2013f1805f9002fca017e6013f400dfa408fd4067eb023f6015fb406fdc087ef0c3f8891fc890fe6cd7f4,
    0x205e01030008230041c802128010a600856804328021e601100008a200457c022c40116b008b98045fc023020118e008d00046e002374012030091b00497c024e4012850095b004bd0025fc01359009ba004ec8027e00142400a160050f0028b80147700a3f8052380295e014b100a5e805370029f80151600a9380555002aac0156900ab68055c002afc0159900ad08056b002b94015e900afa8057f402c1c0162800b218059c802d180168d00b52005aa802d70016c500b73005be802e060171700b9f005d0002e940175600bb2005e0802f0e0179500bcd005e8802f6e017b800bdd805efc02f8a017c600be5005f3804f9e017d000be9005f4c04faa017d700bed005f6c02fba017de00bef805f8008fc2037e200bf1805f9402fcc027e7013f400dfa40cfd4017eb023f6019fb40efdc097ef0c3f888dfc890fe6cd7f4⟩⟩,
   ⟨2357,5,(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
   [(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380574002c020160200b0700586402c560163600b2680595802cb80166400b338059b002cdc0167500b44005a3002d1c0169300b52009ae002d86016ce00b67805b4402dae016d80136d005b8402dc6016e700b77805bd002df0016fa00b81805c4402e2a0171800b8e805c8c02e680174500ba7009d3c02ea60175600bad805d7404ebc0176200bb4005da402eec0177700bbc005df802efe0178c00bc6805e3802f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x20100101600819804160020c00106e008390042380211e010940084f00428002154010b00085a0042d80218c010c80086b8043a8021d80110000883804420022160111b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200)],
   ⟨14,1,0x102f008230041c802128010a0008650043cc02200011070088d804510022be0116b008b98045fc023120118e008d00046b802374011fb00906004a140256a012b60097a004bf80260a01310009b2804dd00271a01395009f2004fc0028120143c00a23005170028e20148300a47005370029f80151600a938054e002a740157000ab98055f802b0a0159900ace0056b002b8e015ca00afe8058a802c980168600b46005a3802d34016a400b55005adc02d7e016ce00b6d005b9802e060171700b91805ca002e720174000ba7805d5802eb20175d00bb8805df802f1c0179100bca805e6802f380179e00bd0805e8c02f4a017b000bd9805ee802f76017c400be2805f1802f98017ce00be7805f4402fa4017d3013ea809f5c02fb0017d9013ee005f7402fbe027e101bf1009f8c02fca047e601bf380dfa004fd2077ea023f5811fb008fda047ee0c3f8891fc890fe6cd7f4,
    0x102f008230041c802128010ca008798044000223601144008af804588022d601173008bf8046240231c011a0008d70046e8023f60120c00942804ad8025e8012fe00982804d940271a01395009f2004fc0028780144600a2e00520c0291c014b100a5e805330029ae014dc00a7e00549c02a740154a00ab80055f802b320159c00afe80580402c980168600b46005a6802d48016aa00b5c005b0002d9c016e600b81805c5c02e800175600bae805db802ee20177e00bc1005e3802f220179500bcd005e8c02f74027bb00be2005f1402f8c017ca00be6005f3802fa2017d200bea805f5802fb0017dc00bee809f7c02fc2047e200bf1805f9404fcc027e700bf4005fa40cfd4027eb00bf6015fb406fdc097ef0c3f8805fc890fe6cd7f4⟩⟩,
   ⟨4813,5,(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b1580593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab18055a402ada0157000ac280566402b3c015ac00adf00570402b8e015ce00ae800580402c040160e00b0c8058ac02c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0xa014f200a7a0053f002a2c0153d00aaa8055a402ada0157000ac280566402b3c015ac00adf00570402b8e015d000b0080580802c1c0161900b1580593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175600bad805d7404ebc0176200bb4005da402eec0177700bbc005de402efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe83 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900525002934014ab00a5a00535c029b * 2^3200),
    (0xe014dd00a790053d0029f80151600a9e80555402ad20156d00ab800561402b320159e00ad60056f802b82015c700ae700574002c020160200b0700586402c560164d00b2b00597002cc80166700b360059b802cea0168800b46005a3802d26016a40135c005b0c02d8a016cf00b68805b5c02db0026da00b70805b8c02dce016ef00b7a005be002df40170300b88805c5402e300171d00b91805cd002e8a0174e013a7805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e2802f180178d00bc7805e4802f2a02796013cc005e6402f34017a000bd080de8802f46017a600bd3805ea802f56017ac00bd8005ec804f66037b400bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe84 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802160010b40085b00431802190010d7008750043b002200011070088400442c022780115d008af0045ac022e601176008bf0046600234e011c5008e6804758023b2011e9008fe0047f402440012330091a004914024900126300938804a1402510012900094f804ad40256c012c60096c004c400263e013240099a804cf4026ae01362009bc004e100271001399009d9804ee002780013db009f8005044028260141700a160050b8028b00145c00a35805208029240149a00a558052d0029a * 2^3200)],
   ⟨20,6,(0xce009ed804fc0028220141300a0c0050b00285c0144200a2e005208029240149400a4d0052ac02968014f400a7e00545802aaa0155a00ab18055a402ad80157000abf80561402b2e0159900acf00568002b58015ce00ae800575c02c040161900b1800593402cac0165c00b2f80599002cce0166c00b37005a2002d18016a400b58005b1402db0026da00b71805bbc02de8016f800b7d005c0c02e180171500b8c005c7402e460172b00b9a005ce802e940174e00ba7805d5802eb60175d013af005d8802ed00177400bbb805de002ef20177e00bbf805e0802f060178900bc5005e3402f1e0179000bc9005e5402f2c0179800bcc805e6802f38017a200bd1805e9002f4e017ab00bd8005ec802f6c017b900bdd805ef002f82017c300be2005f1802f8e037c800be4805f2802f96017cd00be7005f3c02fa0037d101be9005f4c02fa8057d500beb005f5c02fb0027d900bed805f7002fba017de023ef811f8002fc2017e200bf1805f9002fca067e6043f4011fa410fd4017eb053f6035fb416fdc017ef18bf8925fc922fe79d7f4 * 2^0 +
      0x804004058020b001060008370041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021d8010fc0088000441c022780115d008af0045ac022e601176008bf0046480232601198008cd80469c0238a011cd008ec80477c023d2011f8008fd0047f0023fa01218009100048cc0246801245009318049c00250a012900094f804a8402548012ac0095a804ad80257e012d800970004c7c0267a01357009b1004de00271001399009cd004ecc0278e013 * 2^3200),
    (0x1800a160050b8028840145c00a41005248029280149a00a558052d0029e8014fc00a8b00555402ab40156300ab48055b002ae00157f00ac280565c02b320159e00ad00056b002b8e015ce00ae800575c02c040161900b1800593402cac0165c00b2f80599002cce0166c00b37005a2002d18016a400b58005ae002d86016c500b6c009b6802dc6016ef00b7a005be002df40170300b86005c5402e300171d00b91805cac02e680173a00ba5005d3802e9e0175600bad805d7404ebc0176200bb4005dd002eee0177800bbc805df402efc0177f00bc1005e0c02f120178a00bc6805e3c02f200179200bca805e5802f300179900bcd005e7002f40017a100bd1005e8c02f48017a600bd3805eac02f58017b000bd9005ed802f72017bb00bde005f0402f86017c400be380df2002f92017ca00be5805f3402f9c027cf00be800df4406fa4017d300bea015f5402fae017d800bed805f7002fba027de023ef811f800cfc4017e300bf2005f940cfcc017e7043f4011fa410fd4097eb053f6035fb416fdc017ef18bf8925fc922fe79d7f4 * 2^0 +
      0x2010010160082c004180020dc010720084700423c021280109e008500042a802160010b40085b00431802190010d7008760043f002200011070089e004574022bc0116b008b98045d8022fc01192008c980466002336011a7008e2804734023b2011df008f48047e0023f4011fc008fe80486002440012330091a004914024c60127000942804a400253e012a100952004ab00256a012b60095f804b60025c0013100098f804cd40267a01357009b1004de00270801388009cc804e6802766013b8009e3804f38027b6013f000a0880504c0282e014 * 2^3200)⟩⟩,
   ⟨7477,5,(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c0160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c0160100b0100583802c320162b00b1b0058e002c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a000bd080de8802f46017a600bd3805ea802f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0xa014f200a7a0053f002a2c0153d00aaa8055a402ada0157000ac280566402b3c015ac00adf00570402b8e015ce00b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a28005160028b80146b00a4100524802934014ab00a5a00535c029b * 2^3200)],
   ⟨22,3,(0x8200a4900526802956014b400a6500535c029e4014f400a7e00545802a3a0155500ab100559802ae00157b00ac280566402b3c0159f00ad60056c002b64015be00ae480573002b9c015e300b0080580802c320162b00b1b0058e002c9a0165600b3200599c02cd80166f00b3c805a0002d020168700b44005a3002d26016a40135c005b1402d9a016d100b6b805b6004db4016e300b77805bd002df0016fa00b81805c4402e2a0171800b8e805c8c02e680173a00ba2805d3804e9e0175600bad805d7404ebc0176200bb2805da002ed20177400bbb005de002efc0178500bc4005e3402f1e0179200bca805e6002f320179a00bce005e8006f44017a300bd2805eac02f60017b301bda005ed802f6e017b900bdd009eec02f78017bd00be0805f0c04f88027c600be3805f2002f94017cb00be6805f3802f9e017d001be880df4808fa6057d500beb009f5c02fb2017da01bed805f7002fba017de023ef811f8008fc2017e2033f1805f9002fca067e6043f4011fa402fd4017eb053f6005fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b6008630043200219a010d7008740043a8021d80110000883804420022160113c008ae8045ac022e601175008bb0045f802330011a5008d38046b00237c011c5008e680473c023b2011e9008fe0047f402440012330091a004914024900126300938804a14025200129f0095a804ad8025b0012f70098c004c7c0267a01357009b0004d88026da01378009bd804e200272e013b3009e0004f60027b6013f000a088050500285c0143600a28005160028b8014 * 2^3200),
    (0x8200a4900526802956014b400a650053c8029e8014fc00a8b00547402aaa0156200ab30055c002af60158500acc80567802b3e015ac00ad80056c802b7c015c900ae600573802bc60160200b0c8058ac02c6c0163800b2680595802cc80166700b360059bc02cf20168000b40805a1c02d100168c00b49805a9004d70016c500b66805b4402dae016d80136d005b8c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005ce802e8a0174e013a7805d5802eb60175d013af005d8802eca0176800bb4805dd002eec0177800bbf005e1402f100178d00bc7805e4802f2a0179600bcc005e6402f340179c00bd000de8802f46017a500bd5805ec002f66037b400bdb005edc02f72017ba00bde005ef402f82017c3013e2009f1802f8e017c800be5005f2c02f9a017ce00be7805f4006fa2037d2023e9815f5402fac027d700bec005f6402fb4037db00bee005f7402fbc047df023f0011f8402fc4067e300bf2005f940cfcc017e7043f4011fa402fd4017eb053f6005fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x10080080b0040cc020b001060008370041c80211c0108f0084a00427802140010aa008580042d00216c010c600864004334021ae010e8008750043b002200011070088400442c022780115d008b58045cc022ea01176008bf0046600234a011a7008d60046f80238a011cd008e7804764023d2011fc008fe804880024660123400922804920024c60127100942804a400253e012b50095b004b60025ee013180098f804cf4026ae01360009b1004db4026f00137b009c4004e5c02766013c0009ec004f6c027e00141100a0a00505c0285c0143600a28005160028b8014 * 2^3200)⟩⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem pieces0_ok : ∀ e ∈ pieces0, e.Correct := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def pieces1 : List Entry :=
  [⟨33347,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802968014d700a6e8053c8029e * 2^3200),
   [(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba0015ee00b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802968014d700a6e8053c8029e * 2^3200),
    (0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba0015ee00b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802968014d700a6e8053c8029e * 2^3200)],
   ⟨22,5,(0x8200a4900526802968014f200a7a0053e0029f80150100a8b00555402ae00158500ac500566402b3c015ac00adf00570402b8e015ce00ae80057b802c040161500b0c8058ac02c6c0164d00b2800595802cc00166400b338059b002cdc0167f00b43005a2002d180169300b52005ab404d70016ba00b61805b1402d92016d700b6c009b6802dc2016e300b77805bd002df0016fa00b81805c4402e2a0171800b8e805c8c02e680173a00ba2805d3802eaa0175600bad805d7404ebc0176200bb2805da002ed20176f00bba005dd802ef00177a00bbf005e3402f1e0179200bca805e5802f300179900bcd005e6c02f38017a000bd080de8802f46017a600bd5005eac02f60017b200bd980ded002f6c017b700bdc805ee802f76017bc00bde805efc02f82017c3013e2009f1802f8e017ca00be6805f3804f9e017d001be880df4808fa6057d500beb005f5c02fb2017da01bed805f7004fba017de023ef811f8002fc2067e2033f1805f9002fca067e6043f4011fa410fd4097eb053f6005fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x10080080b0040cc020b001060008370041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021ca010ea008760044000220e0110800885804444022780115d008b58045cc022ec0117e008cc00469c0238a011cd008ec8047a4023f8011fd009100048c4024660123400922804920024c60127100942804a400253e012b50095b004b1c025b0013100098e804c7c0266a0133d009a1804d5c026c401378009c2004e2002766013b8009e0004f6c027e00140c00a0880504c0282e0142e00a2c00517002900014 * 2^3200),
    (0xf400a7c0053f002a020151600aaa8055c002b0a0158a00acc80567802b58015be00ae080571c02b9c015d000af700580802c2a0161900b158058d802c9a0165000b2b00598002cc80166700b360059b802cfe0168600b44005a3002d26016a400b56809ae002d74016c300b62805b2402da2016d700b6c009b6802dc2016e300b77805bd002df0016fa00b81805c4402e2a0171800b8e805c8c02e680173a00ba2805d3802eaa0175600bad805d7404ebc0176200bb2805da002ed20176f00bba005dd802ef00177a00bbf005e3402f1e0179200bca805e5802f300179900bcd005e6c02f38017a000bd080de8802f46017a600bd5005eac02f58017b000bd9005ecc06f68017b600bdb805ee402f74017bb00bde005ef402f7e017c100be1809f1004f8c017c700be4005f2802f9a017ce013e7805f4006fa2037d2023e9815f5402fac027d700bec009f6402fb4037db00bee009f7404fbc047df023f0011f840cfc4067e300bf2005f940cfcc017e7043f4011fa410fd4097eb053f6005fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x20100101600819804160020c00106e008390042380211e010940084f00428002154010b00085a0042d80218c010c80086b804394021d4010ec0088000441c022100110b008888044f0022ba0116b008b98045d8022fc01198008d38047140239a011d9008f48047f0023fa01220009188048cc02468012450092400498c024e20128500948004a7c0256a012b600963804b60026200131d0098f804cd40267a01343009ab804d88026f001384009c4004ecc02770013c0009ed804fc0028180141100a0980505c0285c0145800a2e005200029040149200a4d0052d0029e4014 * 2^3200)⟩⟩,
   ⟨38197,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a000bd080de8802f46017a600bd3805ea802f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x10080080b0040cc020b001060008370041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021d4010ec0088000441c022100110b008960044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009a4004d5c026c401378009c2004e2002732013b3009dc004f00027b6013f000a0880504c0282e0142c00a17005160028b80146b00a4100526802956014b400a6b805374029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044b0022780115d008b58045cc022ec0117e008cc00469c0238a011cd008eb004764023d2011fc008fe804880024660123400922804920024c60127100942804a20025200129f0095a804ad80258c012d800988004c7c02648013350099e804d5c026c401378009c2004e2002732013b3009dc004f00027b6013f000a0880504c0282e0142c00a17005160028b80146b00a4100526802956014b400a6b805374029e * 2^3200),
    (0xa014f200a7a0053f002a2c0153d00aaa8055a402ada0157000ac280566402b3c015ac00adf00570402b8e015ce00ae800580402c040160e00b0c8058ac02c6c0164d00b2b00597002cc80166700b360059b802cea0168800b46005a3802d26016a40135c005b0c02d8a016cf00b68805b5c02db0026da00b70805b8c02dce016ef00b7a005be002df40170300b88805c5402e300171d00b91805cd002e8a0174e013a7805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe83 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022f00117e008cc00469c0238a011cd008eb004764023d2011fc008fe804880024660123400922804920024c60127100942804a20025200129f0095a804ad80258c012d800988004c7c02648013350099e804d5c026c401377009bc004e100271001399009d9804ee002780013db009f8005044028260141700a160050b8028b00145c00a3580520802934014ab00a5a00535c029b * 2^3200)],
   ⟨20,8,(0xdb009f8005044028260141700a128050b4028b00148200a4d0052ac02968014ec00a790053d0029f80151200a8b00549802aaa0156d00ab80055e402b0a0159900acf0056b002b8e015ce00ae800577402c040160e00b0c80587402c560163600b2b00597002cc80166c00b370059d402d180169300b52005ac004d70016ba00b61805b4402dae016d80136d005bbc02de8016f500b7c005be802e060170400b89005c5402e2c0171800b8e805c8c02e680174000ba2805d1c04e9e0175600bad805d7404ebc0176200bb4005dac02ee80177600bbc005de802efc0177f00bc6805e3c02f240179500bcb005e5c04f300179900bcd005e7002f40017a100bd1005e8c02f4c017ab00bd8005ec802f68017b600bdc005ee802f76017bc00be1809f1002f8a017c600be380df2002f94017cb00be6809f3c02fa0037d101be9005f4c0afaa017d6013eb805f6002fb2027da01bed805f7002fba017de00bef811f8008fc2067e200bf1805f9002fca067e6043f4005fa410fd4097eb00bf6005fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042c002168010b600863004320021ae010ec0087d8044000220e0110b008960044c8022760113c008ae8045ac022e601176008bc0046600234e011b2008e2804734023b2011e8008fe0047f402402012140090c8048a002466012340092280498c024f20128500943004a4002524012960094f804ad40256c012d40096a804b60025da013100098f804cd40267a01348009a5804d4c026ae01362009bb804de0026fe01384009c4004e4c0275a013b3009dc004f0002792013 * 2^3200),
    (0xab00a5a0053b0029e4014f400a7e00544802a2c0152600aaa8055a402ada0157000abc80561402b320159e00ad600571c02b9c015d000aee80580802c1c0161900b0e8058ac02c6c0165600b2e00599002cce0166c00b370059d402d100168c00b49805a9002d60026b800b5d005b0c02d8a016d100b6b805b6004db4016e300b77805bd002dea016f800b7d005c0c02e080171200b8a805c5802e300171d00b91805cd002e800174500ba3805d3802eac0175b00bae809d7802ec40176800bb5805dd002eec0177700bbc005de802efc0177f00bc6805e3c02f2401795013cb005e5c04f300179900bcd005e7002f40017a100bd1005e8c02f4c017ab00bd6005ec002f64017b400bdb005ee002f76017bc00bde805f0402f86027c400be2809f1802f8e037c800be5005f2c02f9a027cf00be800df4406fa4017d300bea015f5402fac017d700bec005f6404fb4037db00bee005f7404fbc047df023f0011f840cfc4017e300bf2005f940cfcc017e7043f4005fa410fd4097eb053f6035fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802160010b40085b00431802190010d7008760043ec0220001107008858044b0022640113b0089e004574022d601173008bb0045e0022fc01198008d38046c80238a011cd008ec8047a0023d2011fc008fe8048040242801219009100048a002466012340092280498c024f20128500943004a4002524012960094f804ad40256c012d40096a804b60025da013100098f804cd4026760133d009a0804d200269601353009ab804d88026ee01378009bf804e100271001393009cc804eb402766013b8009e0004f24027b6013f000a0880504c0282e0142500a160050b40285c0145800a2e00520802934014 * 2^3200)⟩⟩,
   ⟨51853,11,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [],
   ⟨9,5,0x1017008100040940205e0103400822804118021140109400865004344021e601113008968044e0022880115f008b58045e8022fe0118e008d00046d002374011f1009028049d8024fc0128c00964804bd00264401331009e1804f780281e0143c00a2680523802938014bc00a6b80537002a140152000a938056b802bc0015e700af88057f402c020164400b36005a9002d54016b800b62805b9402dcc016ec00b88805d0002eac0176f00bba805e2802f2a0179a00bcd805e7c02f52017aa00bd6005eb802f64017ba013dd805efc02f98017ce00be9005f5002faa017d700bec805f6802fb8017dd00bef005f7c02fc0017e1013f1009f8c02fc8017e500bf3805fa006fd2057ea02bf5809fb018fda037ee043f7861fc48efe6cd7f4,
    0x405c02040010250081a004114021140108f0084a00428002168010d10088380444c0225a01138008b58045d8022f4011a7008e2804734023a8011f1008fe804814024ec0127e00946004ad4025860132200998804d5c026e801378009ef004fe80281e0141700a2680527002a140150b00a9000561402b5c015ca00af000579c02be20160200b2200599002cd8016a400b5c005b1402d9a016d800b72805c4402e460176f00bba805dec02efe0178a00bcd005e6c02f380179f00bd2005ea402f54017ac00bd8805ed002f6c017ba00bdd805efc02f82017c400be6005f3802f9e017d000be9005f5402fac017d700bec009f6402fb6017dc00bee805f7c08fc0017e100bf1005f8c02fc8017e501bf3005fa406fd4037eb023f6029fb404fdc0a7ef0c3f8891fc88efe6ce7f4⟩⟩,
   ⟨69499,11,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [],
   ⟨12,2,0x402c020300103200825804140020b601079008478042800214a010aa0085c0044000220e01168008b98045d8022fc011a7008d8004714023cc011ed00909004854024400128500944804ad4025b60131000993004ca0027660141300a0b80508c02872014b500a600053f002a160150f00a8b0054e002a8a0157000ac28056b002b84015c700b0100586002c5a0166400b37005a6402d48016bf00b6c005b6802e3a0172300b92005cc402eac0176000bb0805dc402eec0177800bbd005e0802f0e0179200bcd005e7402f42017a400bd2805eac02f58017b200bda005ed802f72017bb00be1005f0c04f88017c600be4005f2c02f9a017cf00be8005f4402fa4027d300bea009f5402fac017d7013ec805f6c02fb8017dd013ef009f7c06fc0017e1013f1005f9408fcc027e7023f4005fa410fd4047eb053f6021fb410fdc0a7ef0c3f8891fc890fe6ce7f4,
    0x805804060020640104b0082800416c020e401079008478042500213c010a5008550042d00217001168008b58045d8022fc011a7008d80047140239a011e6008f68048480242a012200092f804a240256c012db00977804c400264c01328009ab804e6402766013f000a0980505c028460142c00a1c80517002934014af00a600053b802a1e0154500ab480566402b84015c700b0100586002c500162d00b320059b802d180168d00b5c005b1402db0016dd00b79005c0c02e3a0172400bb0805d8802ec80177100bbc005de802f040178700bce805e8402f46017a500bd5805eb002f64017b600bdc805ef802f82017c200be1805f1004f8c027c800be5805f3402fa2017d200be9805f5008faa017d700bec805f6c02fba027de00bef809f8002fc2027e2023f1805f9404fcc027e7023f4005fa410fd4047eb053f6035fb410fdc027ef0c3f888dfc890fe6ce7f4⟩⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem pieces1_ok : ∀ e ∈ pieces1, e.Correct := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def pieces2 : List Entry :=
  [⟨133387,11,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x80400405802066010470082c004180020dc010720084700423c021280109e008500042a802160010b40085b00431802190010d7008750043b002200011070088400442c022780115d008b58045cc022ec0117e008cc00469c0238a011cd008eb004764023d2011fc008fe804880024660123400922804920024c60127100942804a20025200129f0095a804ad80258c012d800988004c7c02648013350099e804d5c026c401378009c2004e2002732013b3009dc004f00027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c3804e2002732013b3009dc004f00027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0xa014f200a7a0053f002a2c0153d00aaa8055a402ada0157000ac280566402b3c015ac00adf00570402b8e015ce00ae800580402c040160e00b0c8058ac02c6c0164d00b2b00597002cc80166700b360059b802cea0168800b46005a3802d26016a40135c005b0c02d8a016cf00b68805b5c02db0026da00b70805b8c02dce016ef00b7a005be002df40170300b88805c5402e300171d00b91805cd002e8a0174e013a7805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe83 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802160010b40085b00431802190010d7008750043b002200011070088400442c022780115d008b58045cc022ec0117e008cc00469c0238a011cd008eb004764023d2011fc008fe804880024660123400922804920024c60127100942804a20025200129f0095a804ad80258c012d800988004c7c02648013350099e804d5c026c401378009c2004e2002732013b3009dc004f00027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802946014ab00a5a00535c029b * 2^3200)],
   ⟨15,1,(0xe0098f804c900265c013320099c004cf4026980135c009b1004e1c02732013b3009e1804f80027e0013f3009ff80505c028560142c00a2e0051bc0290c0149200a5180529002956014b400a6b8053f002a6e0155500ab48055c002af40158500ac400566402b68015c100ae700580402c040160600b0c8058d802c9a0165000b2a8059d002cea0167600b3f005a2002d18016a400b57005ac002d62016b800b5d805b1402dc2016e300b77005bbc02de8016f800b81805c5402e300172300b96005cd402e9a0174e00ba7805d5802eba0176000bb3005dd402eec0177700bbd005df402f040178300bc6005e3c02f2a0279600bcc805e6802f360179f00bd0005e8802f46017a500bd3805eb802f64027b400bdb005edc04f76017bc00bdf009f1002f8a017c600be3805f2802f96017ce013e7805f4002fa2027d200be9805f5008faa027d7013ec005f6404fb4017db00bee009f7402fbc047df00bf000df8404fc4037e300bf2005f9404fcc047e701bf4011fa40afd4077eb033f6035fb404fdc117ef18bf8891fc922fe79d7f4 * 2^0 +
      0x200801007008040040500202c01021008238041240209c01058008300041b8020e40108f0084a0042c002168010b600860004320021a4010d7008760043d002200011070089e004514022ba0116b008b980469c0236a011c5008e5004734023d20121a0091a004918024ae0126300937804a040250a0128800948004a7c0254a012b600964804b60025b8012e500977804bc4025f6013 * 2^3200),
    (0xca008690043cc021e801100008838044f00228801145008af8045ac022e60117f008c70046800236a011ba008e50048680248c0125700940804a1402510012a000952804ad40256c012dc00972804bc4025e8012fe00987004c40026480132e00999004ce00269801374009c3804f80027e0013f3009ff8050ac028780145c00a378052180291c0149200a5180529002956014dc00a7e00549c02a6e0157000abf00561402b100159900ada00571c02b94015fd00b0300594002caa0167400b3a8059d802cfc0168c00b52005aa802d5c016b000b58805ae002d76016c500b6d005b9802ddc0170300b91805cb002e6a0174000ba6805d5802ec00176600bb6805dd402ef40177d00bc1805e3002f340179b00bce005e7c02f42017a500bd3805ec002f62017b200bda005ed802f6e017bb00bde005f1002f8a017c700be5005f2c02f9c017cf00be8009f4802fae027da00bed805f7002fba017de013ef80df8404fc4037e300bf2005f9406fcc047e701bf4009fa40afd4047eb023f602dfb40afdc147ef18bf8891fc890fe6cd7f4 * 2^0 +
      0x40100200e01014008108040bc0208c0104700824804138020c0010720084a00428002180010 * 2^3200)⟩⟩,
   ⟨601819,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b00131000992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b00131000992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014be00a6b805374029e * 2^3200),
    (0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175600bad805d7404ebc0176200bb4005da402ee80177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b00131000992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
    (0x8014fc00a8b0054c802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177400bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe83 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b00131000992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200)],
   ⟨22,2,(0x9300a4d0052ac02968014b600a5f00535c029ca014f200a7a0053f002a2c0152e00a988054c802aaa0157000abb00561402b320159e00ad600570002b82015c700ae700574002bc80160100b0100586002c320162b00b170058bc02c6c0164d00b2b00596002cc80166700b370059c802d040168c00b49805a9002d60026b800b62805b4402dae016d80136d005b8402dde016f400b7c005be802e060171100b8a805c6002e3a0172300b92805ca802e680173d00ba2809d3c02eac0175b00bae809d7802ec40176700bb4005dd002eea0177600bbc005df802f1a0178f00bc9005e5002f2a0179600bcc805e6802f38017a100bd1005e8c02f4c017a700bd6005ec002f64017b300bda005ed802f74027bb00bde005f0402f86027c4013e3005f1c02f90017ca00be6005f3402f9c027cf00be800df4406fa4047d300bea015f5402fac027d700bec009f6402fb4037db00bee009f7404fbc017df023f0011f8402fc4017e300bf2005f9402fcc017e7043f4011fa410fd4097eb053f6005fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x80400405802054010330082c004180020d00106e008390042380211e010940084f00428002152010aa008580042d00216c010c60086400435c021d80110000883804428022160113c008ae8045ac022e601174008bb0045f80233a011a7008d88047140239a011d9008fe0047f40240e012200091a00491402490012630093e004a1402520012930094f804ac00256a012b600965004b6002602013100099e804d44026ae01362009bc004e7c02766013c0009ed804fc0028220141300a0b8050b80287e0145800a2e00520802924014 * 2^3200),
    (0xb400a5b0052f8029ca014f400a7e00545802a5c0153100a9900555402ad20156d00ab80055d802b0a0159900acf0056b002b80015c100ae380573802ba0015e400b0100583802c300161900b158058b802c5e0163600b2b00596002cb80166400b338059b802ce40168200b44005a3002d48016b00135c005b0c02d8a016d100b6b805b6004db4016e100b71805bbc02de8016f800b7d005c0c02e220171500b8c005c8c02e4a0172a00b9a005cf402e9c0174f00bab005d6c02eba0275e00bb1005d9c02ed00177400bba805dd802eee0177e00bbf805e3402f1e0179200bca005e5402f2c0279800bcc805e6802f38017a000bd0805e8802f46017a600bd3805eac02f58017b000bd9005ecc02f68017b600bdc005eec02f78017c100be1809f1002f8c017c701be4005f2802f98017ce013e7805f4006fa2037d2023e9805f500afaa017d600beb805f6004fb2037db00bee009f7404fbc047df023f0011f840cfc4017e300bf2005f9402fcc017e7043f4005fa410fd4097eb053f6035fb416fdc017ef18bf8925fc922fe79d7f4 * 2^0 +
      0x10080080b0040a8020b001060008340041b8020e40108e008478042500213c010a0008548042a802160010b40085b00431802190010d7008760044000220e0110a0089e004574022d601173008ba0045d8022fc0119d008d38046c40238a011cd008ec8047a4023f8011fd0090380488002468012450092400498c024f80128500948004a4c0253e012b00095a804ad802594012d800980804c400266a0133d009a8804d5c026c401378009c2004e640273e013b3009dc004f6c027e00141100a0980505c028580142e00a1f805170029040149200a4980526802956014 * 2^3200)⟩⟩,
   ⟨3148693,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e8002f42037a200bd1805e9802f4e017aa00bd5805eb002f60017b2013d980ded002f6c017b700bdc005ee804f76017bc013de805efc02f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200)],
   ⟨27,2,(0x9a00a558052d0029ae014f200a7a0053d4029f80151600a9e80552802a9a0155500ab48055b402ae00158500ac780566402b3c015ac00ae380573802ba0015d300b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d0e0168800b46005a3802d26016a40135c005ae802d86016c500b68805b5c02db0026da00b71805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175600bad805d7404ebc0176200bb3005da002eec0177700bbc005df802efe0178d00bc7805e4802f2a01796013cc005e6402f340179c00bd0005e8406f44017a300bd3005e9c02f52017aa00bd8005ec804f66017b600bdb805ee002f74027bb00bde005efc02f82017c3013e2005f1404f8c017c701be4005f2402f94017cd013e7805f4006fa2037d2023e9805f500afaa017d6013eb805f6004fb2027da01bed805f7002fba017de023ef811f8008fc2067e200bf2005f940cfcc047e7043f4011fa410fd4097eb053f6035fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x80400405802044010330082c004180020dc010720084700423c02128010980084f00428002154010b00085a0042d80218c010c80086980435c021d8011000088380442c0227801158008ae80459c022d601173008bb0045dc022fc01198008d38046f00238a011cd008ec804768023d2011ef008fe0047f402440012330091a004914024900124d00931804a14025100129f0095a804ad8025b0012e400988004c7c02648013350099e804d5c026be01362009bc004e100271001391009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e00520802924014 * 2^3200),
    (0xab00a5a00535c029e4014f400a7a8053f002a2c0153d00aa500553402aaa0156900ab68055c002b0a0158f00acc80567802b58015c700ae700574002ba60160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a1c02d100168c00b47005a4c02d48026b800b5d005b0c02d8a016d100b6b805b6004db4016e300b77805bd002df0016fa00b81805c4402e2a0171800b8e805c8c02e680174500ba7009d3c02eac0175b00bae809d7802ec40176600bb4005dd802eee0177800bbf805e3402f1e0179200bca805e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd4805ea802f56017b000bd9009ecc02f6c017b700bdc005ee804f76017bc00bde805efc02f82017c3013e2005f1404f8c017c701be4005f2402f94017cd013e7805f4006fa2017d2023e9805f500afaa017d6013eb805f6004fb2027da01bed805f7002fba017de023ef811f8008fc2067e200bf2005f940cfcc047e7043f4011fa410fd4097eb053f6035fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x10080080b0040880206601058008300041b8020e40108e00847804250021300109e008500042a802160010b40085b00431802190010d30086b8043b00220001107008858044f0022b00115d008b38045ac022e601176008bb8045f802330011a7008de0047140239a011d9008ed0047a4023de011fc008fe8048800246601234009228049200249a0126300942804a200253e012b50095b004b60025c8013100098f804c900266a0133d009ab804d7c026c401378009c2004e200272201399009d9804ee002780013db009f8005044028260141700a160050b8028b00145c00a4100524802934014 * 2^3200)⟩⟩,
   ⟨15845771,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402c9e0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200)],
   ⟨7,5,0x406c0204601072008478042a802168010e1008800044040220a01173008bf00463c0234e011c5008e680474c023e6011fd0090100497c0250a012b40095b004b24025f801344009aa004d5c026f0013b3009e1804fc00282e0142e00a238052280295e014b700a888054ac02a6c0154100ac180566402bd80160200b140058a802c820164a00b2780595c02cf20168c00b46805a3802d6e016cb00b67005b5402db6016ee00b81805ca002e620173800b9f805d0802ec80177400bbb005de402ef80178e00bcb005eb002f5c017b200bd9805ed002f76017c100be1809f1002f8c017c900be6005f3c02fa0027d1013e9805f5002fac017d9013ed809f7002fba027de00bef811f8004fc2017e2013f1805f9002fca027e600bf400dfa406fd4017eb053f6025fb40cfdc087ef0bbf888dfc890fe6ce7f4,
    0x2036010230083900423c021280109e008550042d0021c20110000880804414022c40116b008b98045d8022fc0118f008d38047140239a011d3008f98048080250a012b40095b004bf00268801354009ab804ecc027e00141700a1700511c028b80148a00a4d0052dc0297a014fc00a8580544402a2c0152b00a9b00550402b32015ac00af600580802c540162b00b2080592802c9e0165700b320059e402d180168e00b52005adc02d8a016cb00b6a805b6002db6016ee00b79005c0c02e2e0172800b9c005cfc02e840175e00bb1005dd002ef20177c00bc8005e5802f34017a000bd1805ec802f66017bb00be0805f0c02f88027c600be4005f2402f98017cf013e8805f4804fa6017d4013ea805f5802fb2037db013ee005f7402fbc027e0013f0809f8804fc6017e5013f3005fa00cfd4027eb053f6011fb40cfdc0a7ef0c3f8805fc890fe6ce7f4⟩⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem pieces2_ok : ∀ e ∈ pieces2, e.Correct := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def pieces3 : List Entry :=
  [⟨52982021,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e0110800885804470022780115d008b58045cc022ec0117e008cc00469c0238a011cd008eb0047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e0110800885804470022780115d008b58045cc022ec0117e008cc00469c0238a011cd008eb0047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200)],
   ⟨25,1,(0x9a00a558052d002972014c900a6680534c029c2014f200a7a0053f002a2c0155500ab48055c002b0a0159900acf0056b002b82015c700ae700574002bee0160200b0500586402c560163600b2280593402c9c0165600b2e00599002cce0166c00b370059bc02d100168c00b49805a9004d70016c500b68805b5802dae016d80136d005b8402dc6016ee00b77805bd002df00170300b83005c4402e260171500b8c005c7402e460172800b9a005cf002e8a0174e013a7805d5802eb40175b00bae809d7802ec40176800bb7005dd002eec0177700bbc005df802efe0178500bc6805e3c02f2801795013cb005e5c02f320179a00bce005e8002f42017a200bd1805e9802f58017ae00bd8005ec802f68017b600bdd005ef002f7a017bf00be0805f0c04f88027c600be380df2002f94017cd00be7009f3c02fa0037d101be9011f4c02fa8057d500beb009f5c02fb0027d900bed00df6c04fba027de023ef811f8008fc2017e300bf2005f940cfcc017e700bf4011fa410fd4097eb053f6035fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x10080080b00407c020660105800830004194020dc010720084700423c021280109e0085000428402154010b00085a0042d80218c010c80086b8043b002200011040088380442c022300111c0089b0044f0022ba01169008b58045cc022ec0117e008ca0046600234e011c5008e68047a4023d4011fc008fe804880024660123400920004920024b00126300942804a400253e012b50095b004b60025f0013100098f804cf4026ae0135b009ae804d88026ce01378009c4004e6402766013c0009ed804fc0028220141300a0b8050b00285c0145800a2e00520802924014 * 2^3200),
    (0xf400a7e00545802aaa0156900ab68055c002b0a0159900acf0056b002b82015c700ae700574002bee0160200b0500583802c320162b00b1b00591402c9a0164e00b2b00597002cc80166700b360059b802cde0168800b46005a4c02d48026b800b61805b1402da2016d600b6b805b6004db4016e100b71805bb802dde016f400b7c005be802e060170600b88805c4c02e2a0171800b8e805c8c02e500173400b9e005d1402e9c0274f00bab005d6802eb60175d013af005d8802ed00176e00bba005dd802eee0177800bbf005dfc02f0a0178d00bc7805e4802f2801795013cb005e5c04f300179900bcd005e7002f40017a100bd1005e8c02f4c017ab00bd6005eb802f60017b200bda005ed802f70017ba00bdd805ef002f7a017bf00be0805f0c04f88017c701be4005f2802f9a017ce013e7805f4006fa2037d2023e9805f500afaa017d6013eb805f6004fb2017da01bed809f7404fbc047df023f0011f840cfc4017e300bf2005f940cfcc017e7043f4011fa410fd4097eb053f6035fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x2010010160080f8040cc020b001060008328041b8020e40108e008478042500213c010a0008508042a802160010b40085b00431802190010d70087600440002208011070088580446002238011360089e004574022d20116b008b98045d8022fc01194008cc00469c0238a011cd008f48047a8023f8011fd009100048cc024680124000922804920024b00126300942804a400253e012b50095b004b60025f0013100098f804cd40267a01357009ad804d74026c401367009bc004e100271001399009d9804ee002780013db009f8005044028260141700a160050b8028b00145c00a4100524802934014ab00a5a0052e402992014cd00a69805384029e4014 * 2^3200)⟩⟩,
   ⟨538756213,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x2010010110080900405802066010510082c004180020dc010720084700423c021280109e008500042a802160010b40085b00431802190010d7008750043b002200011070088400442c022780115d008b58045cc022ec01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fac027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0xa014f200a7a0053f002a2c0153d00aaa8055a402ada0157000ac280566402b3c015ac00adf00570402b8e015ce00ae800580402c040160e00b0c8058ac02c6c0164d00b2b00597002cc80166700b360059b802cea0168800b46005a3802d26016a40135c005b0c02d8a016cf00b68805b5c02db0026da00b70805b8c02dce016ef00b7a005be002df40170300b88805c5402e300171d00b91805cd002e8a0174e013a7805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a000bd080de8802f46017a600bd3805ea802f56017ac00bd8005ec804f66037b400bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe83 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802160010b40085b00431802190010d7008750043b002200011070088400442c022780115d008b58045cc022ec01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d84026c401378009c2004e2002732013b3009dc004f00027b6013f000a0880504c0282e0142c00a17005160028b80146b00a4100524802934014ab00a5a00535c029b * 2^3200)],
   ⟨9,14,0x808804048020a2010720083f00425002154010b400868004400022920115b008b58045cc022ec011cd008ee0048800247a0125f00937004a140255c012b600967804b40025b601310009ab804d8402732013eb009f80050600285c0143200a20805180028e8014af00a7e0053fc02a2c0153800acc8056b002b5a015c700afe00588402c500162a00b320059d402d180168d00b58005adc02d7e016d800b79005be802e060171b00b94005cf002ea20175d00bb2005db002eee0178700bc8005e4c02f2a0179600bd0805eb002f64017b600bdd805ef802f7e017c100be2005f1402f90017cf00be8809f4804fa6017d4013ea805f5802fb2027da00bed805f7404fbc027e0013f0805f9002fca047e601bf380dfa006fd2057ea023f5829fb01afda087ee0c3f888dfc890fe6ce7f4,
    (0x2e00a19005104028940145800a300051d002934014a200a5a0052f4029ae014f200a7e0053fc02aaa0156900ab68055c002b0a0158900acc80567802b4e015ad00ae080571c02b9c015d000afe00580402c040160e00b0c80587802c420163600b1b80593402cb80166400b338059b002cea0167800b46005a4c02d60016bb00b61805b6002db4016e100b77805bd002df0016fa00b81805c4402e2a0171700b8c005c6c02e3a0172300b98805cd002e780174500ba7805d4402eac0175b00bae805d7802ec40176c00bbb005ddc02ef00177b00bbf805e2802f1a0179000bc9005e4c02f2a01796013cc005e6402f38017a000bd0805e8802f46017a600bd5805eb002f5c017b000bd8805ed002f6c017b8013dd809ef402f7c017bf00be0809f1002f8a017c600be380df2002f9a017ce00be7805f4002fa2027d2023e9805f5002faa017d6013eb805f6004fb2027da00bed809f7404fbc027df023f000df840cfc4017e300bf2005f940cfcc047e7043f4011fa40cfd4097eb053f6035fb410fdc167ef183f8925fc922fe79d7f4 * 2^0 +
      0x20100101100809004058020660104a00828804160020dc010720083f0042380211e0109e0084f80428002154010b00085a0042d802178010c600864004340021ae010ec0088000441c0221601149008ad804574022c401173008bb0046600234e011c5008e6804764023b8011fc008fe8048800245c012330091a0048f40248a01248009318049b80250a0128800948004a7c0255c012b50095b004b3c025a0012d80096d804ba0026200131f00992004cd40266e0133d009ab804d84026c401378009c2004e2002732013b3009dc004f00027d6013f000a0b80506002858014 * 2^3200)⟩⟩,
   ⟨795217607,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba01173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba01173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a500253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200)],
   ⟨26,1,(0x8200a4900526802956014b400a790053d0029f80150c00a8b0054a402aaa0156900ab800561402b320159e00ad60056f802b8c015c700ae700574002c040161900b158058d802cac0165c00b3200599c02cd80166e00b3a805a2002d180169300b52005ad002d6a026b800b62805b5c02db0026da00b71805bbc02de8016f800b7d005c0c02e080171100b8a805c6002e340171d00b91005c8c02e4a0173400ba2805d3804e9e0175600bad805d7404ebc0176200bb3005da002ed20177700bbc005de802ef80177e00bbf805e3402f1e0179200bca805e5802f2e0179800bcc805e6802f380179d00bd0005e8406f44017a300bd3005e9c02f56017ac00bd8005ec802f66037b400bdb005edc02f72017ba00bdd805ef002f7a017c100be1805f1002f8a017c701be4005f2802f96017cd013e7805f4006fa2037d2023e9805f500afaa017d6013eb805f6004fb2027da01bed805f7004fbc047df00bf0005f8402fc4067e300bf2005f940cfcc047e7043f4005fa410fd4097eb053f6035fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x804004058020380102c008198040ec0209001058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ac010d7008750043b0021fe0110000883804420022160113c008a300455c022ba01173008bb0045f80232201195008cc00469c0235e011c5008e6804764023d2011f7008fe004880024660123400922804920024c6012710093d804a1402510012900094a004a7c0256a012b60095c804b60025f4013100098f804c90026720133d009ab804d880271001399009d9804ee802780013db009f8004fc4028100141100a0980505c028580142e00a2c005170028da014 * 2^3200),
    (0x9200a4d0052ac02968014f200a7a0053f002a180151600a9480555402ad20157000ac280566402b3c015ac00adf00571802b8e015ce00ae800580802c320162b00b1b00595802cb80166400b338059b002cdc0167500b44005a3002d26016a400b5a005ad404d70016c500b6b805b6004db4016e300b77805bd002df0016fa00b81805c1002e220171500b8c005c6802e3a0172200b91805cd002e8a0174e013a7805d5802eb60175d013af005d8802ecc0176800bb4805dd802eee0177800bbd005df002efc0177f00bc6805e3c02f240179500bcb005e5c02f300179900bcd005e7002f3a017a000bd080de8802f46017a600bd3805eac02f58017b000bd9005ecc06f68017b600bdb805ee402f74017bb00bde005ef402f82017c3013e2005f1802f8e037c800be5005f2c02f9a027cf00be800df4406fa4047d300bea015f5402fac027d700bec009f6404fb4037db00bee005f7404fbc047df023f0005f8402fc4067e300bf2005f940cfcc017e7043f4005fa410fd4097eb053f6035fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x10080080b00407002058010330081d804120020b001060008370041c80211c0108f0084a00427802140010aa008580042d00216c010c600864004358021ae010ea008760043fc02200011070088400442c0227801146008ab804574022e601176008bf0046440232a01198008d38046bc0238a011cd008ec8047a4023ee011fc008fe804880024660123400922804920024c6012710093d804a1402520012940094f804ad40256c012b90096c004be8026200131f0099c804cf4026ae01362009bc004e2002732013b3009dd004f00027b6013f0009f8805020028220141300a0b8050b00285c0145800a2e0051b402904014 * 2^3200)⟩⟩,
   ⟨3336809191,11,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e0110800885804574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e0110800885804574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d002474012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e0110800885804574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d002474012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0xa014f200a7a0053f002a2c0153d00aaa8055a402ada0157000ac280566402b3c015ac00adf00570402b8e015ce00ae800580402c040160e00b0c8058ac02c6c0164d00b2b00597002cc80166700b360059b802cea0168800b46005a3802d26016a40135c005b0c02d8a016cf00b68805b5c02db0026da00b70805b8c02dce016ef00b7a005be002df40170300b88805c5402e300171d00b91805cd002e8a0174e013a7805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe83 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802160010b40085b00431802190010d7008750043b002200011070088400442c022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc024680123a00922804920024c60127100942804a20025200129f0095a804ad80258c012d800988004c7c02648013350099e804d5c026c401378009c2004e2002732013b3009dc004f00027b6013f000a0880504c0282e0142c00a17005160028b80146b00a4100524802934014ab00a5a00535c029b * 2^3200),
    (0xe014dd00a790053d0029f80151600a9e80555402ad20156d00ab800561402b320159e00ad60056f802b82015c700ae700574002c020160200b0700586402c560163600b2680595802cb80166400b338059b002cdc0167500b44005a3002d1c0169300b52009ae002d86016c500b67805b4402dae016d80136d005b8402dc6016e700b77805bd002df0016fa00b81805c4402e2a0171800b8e805c8c02e680174500ba7009d3c02eac0175b00bae809d7802ec40176800bb4805dd802eee0177800bbf005dfc02f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a000bd080de8802f46017a600bd3805ea802f56017ac00bd8005ec804f66037b400bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe84 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802160010b40085b00431802190010d7008750043b002200011070088400442c022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048c8024660123400922804920024c60127100942804a20025200129f0095a804ad80258c012d800988004c7c02648013350099e804d5c026c401378009c2004e2002732013b3009dc004f00027b6013f000a0880504c0282e0142c00a17005148028b00145c00a35805208029240149a00a558052d0029a * 2^3200),
    (0x8014d700a6e8053c8029e8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175600bad805d7404ebc0176200bb4005da402eec0177700bbc005df802efe0178d00bc7805e4802f2a02796013cc005e6402f34017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe85 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802160010b40085b00431802190010d7008750043b002200011070088400442c022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048c80246601234009228049200249c0126300938804a1402510012900094f804ad40256c012c60096c004c400263e013240099a804cf4026ae01362009bc004e100271001399009d9804ee002780013db009f8005044028260141700a160050b8028a40145800a2e0051ac029040149200a4d0052ac0296 * 2^3200),
    (0x8014d700a6e8053c8029e8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a3002d1c0169300b52009ae002d86016c500b64005b4402dae016d80136d005b8402dc6016e700b77805bd002df0016fa00b81805c4402e2a0171800b8e805c8c02e680174500ba7009d3c02eac0175b00bae809d7802ec40176800bb4805dd802eee0177800bbf005dfc02f180178d00bc7805e4802f2a02796013cc005e6402f340179c00bd0005e8406f44017a300bd3005e9c02f54017ac00bd8005ec804f66037b400bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe86 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802160010b40085b0043080218c010c80086b8043a8021d80110000883804420022160115d008b58045cc022ec0117e008cc00469c0238a011cd008eb004764023d2011fc008fe80488002466012340091d004914024900124e009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac0296 * 2^3200),
    (0x6014b400a6b805374029e4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b2002d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6805e3c02f2401795013cb009e6002f320179a00bd0005e8406f44017a300bd3005e9c02f54017ac00bd8005ec804f66037b400bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe87 * 2^0 +
      0x20100101600819804160020c00106e008390042380211e010940084f00428002154010b00085a0042d802184010c60086400435c021d4010ec0088000441c022100110b008ae8045ac022e601176008bf0046600234e011c5008e6804758023b2011e9008fe0047f40244001232009198048d002474012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a490052680295 * 2^3200),
    (0x4014ab00a5a00535c029ba014f200a7a0053f002a2c0153d00aaa8055a402ada0157000ac280566402b3c015ac00adf00570402b8e015ce00ae800580402c040160e00b0c8058ac02c6c0164d00b2b00597002cc80166700b360059b802cea0168800b46005a3802d26016a40135c005b0c02d8a016c800b68805b5c02db0026da00b70805b8c02dce016ef00b7a005be002df40170300b88805c5402e300171d00b91805cd002e8a0174e013a7805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3402f1e0179200bca809e5804f300179900bcd005e8406f44017a300bd3005e9c02f54017ac00bd8005ec804f66037b400bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe88 * 2^0 +
      0x20100101600819804160020c00106e008390042380211e010940084f00428002154010b00085a0042d802184010c60086400435c021d4010ec0088000441c022100110b00894804574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009190048cc024680123a00922804920024c60127100942804a20025200129f0095a804ad80258c012d800988004c7c02648013350099e804d5c026c401378009c2004e2002732013b3009dc004f00027b6013f000a0880504c0282e0142c00a17005160028b80146b00a410052480293 * 2^3200)],
   ⟨19,10,(0x3a008a1804510022ac0115f008b58045cc022fe01187008c50046300231c011a0008dd00470802398011e0009178048c8024740124b00927004944024d00128500944004a680256c012f40097f004c84026480135c009b9004e240276c013db009f8005038028780144e00a29005170028e40147800a4700524802956014dc00a750053f002a4e0156500ab80055f802b0a0159900ad80057cc02bfa015fe00b1700596c02cba0167500b3e005a3002d48016aa00b58005aec02d8a016c800b69805b9802dee0170200b81805c2c02e180170d00b87005c5c02e460172f00b9a805d0002ec40176d00bba805e1402f180178e00bc9005e5402f300179a00bce005e9002f4e017a800bd4805ec002f64017b400bdb005edc02f72017ba00bdd805ef002f88017c500be3805f2402f94017cb00be6805f3802fa0017d1013e9005f4c02fa8037d500beb005f5c04fb0027d9013ed005f7002fba017de013ef80df8404fc4057e300bf2005f940afcc047e700bf4009fa40afd4077eb043f602dfb414fdc0f7ef18bf8891fc890fe6cd7f4 * 2^0 +
      0x817804118020c0010720083a8041f002128010a2008590042d402184010ca008798044000220e011150088e80449c02252011 * 2^3200),
    (0x100098f804c840267e01357009b9004e140271001389009d8804ecc027b6013f000a0700505c0285c0144e00a29005170028f00149200a558052d0029d2014ea00a7e0054d002aaa0155d00ab200559402ae00159900ae080571c02b9c015f300aff00580802c320162e00b1b00596c02cba0166400b360059c402cea0167c00b42805a2002d18016a400b58005ae002d76016c500b64005b4c02db0016e100b71805bb802de2016f400b7b805c0802e060170b00b86005c3402e1c0171500b8b805cbc02e720173f00ba7005d5802eba0176200bb6805dd402eec0177c00bc1005e3802f2a0179600bcc005e6802f380179e00bd0805e8802f48017a500bd3005e9c02f50017a900bd8005ec402f64017b400bdb005ee402f74017bb00bde005f0404f88017c700be4005f2402f94017cb00be6805f4004fa2027d200be9805f5002faa017d600beb805f6004fb2027da00bed805f7004fba017de023ef80df8006fc2037e201bf1805f9002fca067e6013f3809fa40efd4097eb053f602dfb414fdc0f7ef18bf8921fc890fe79d7f4 * 2^0 +
      0x8040040300201c0103a0082c004180020dc010720083a8041f00211e01094008510042a802160010b20085a0042d402184010c80086b8043b002200011140088a8044740224e011290089d00450c022ac0115d008b58045cc022ec0117e008c38046280231801198008d38047080238a011cc008e6804780023d201220009178048c8024660123a00925804938024a801267009340049e00250a012900094d004a7c0256c013 * 2^3200)⟩⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem pieces3_ok : ∀ e ∈ pieces3, e.Correct := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def pieces4 : List Entry :=
  [⟨48866499161,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x8014fc00a8b0054a002a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fa8027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200)],
   ⟨19,2,(0xe7009f500502c0281e0141700a25005164028e40149a00a510052d0029ae014ee00a8100545802a500153900aa080555402ab60156400abc0055f402b060158900ac900569c02b54015ac00ad700573802be0015f100b0000580402c040161900b0f00588c02c6a0163600b1b80593402cc80166c00b378059e002d0a0168800b4a805ab002d60016ce00b6c005b8c02de2016f400b85805c5402e580172f00b9c805cfc02e8a0174800ba7005d3c02eb20175d00baf005d8802ed80176f00bba805dd802ef00177b00bbe005e0402f040178300bc4005e2802f160178e00bc8005e4402f2c0179b00bcf005e7c02f40017a200bd1805e9402f50017aa00bd6005eb802f60017b200bda005ed402f74027bb00bde009ef402f82017c3013e2005f1402f8c017c700be4005f2402f96017cd00be8009f4404fa4037d300bea009f5402fac027d700bec009f6402fb4027db00bee005f7404fbc047df01bf0005f8404fc4047e300bf2005f940cfcc027e7023f4011fa40efd4067eb043f6025fb40cfdc0c7ef183f8921fc88efe79d7f4 * 2^0 +
      0x8040040300201c010100080d0040e4020740103f00825004160020dc01084008478042780213e010b00085a0042f002190010d10086b804438022280115d008b08045bc022ec01198008d10046900234e011c3008e2804734023b0011e90090100489c024580122e0091980491c024a2012540093c004a400253e012b80095e004b0c025d0013020098f804cc40266e0133f009ab804db0026e00137d009c4004ecc0276c013 * 2^3200),
    (0x2e00a2c805208029100149a00a588052d0029e8014fc00a810054a002a720155500aad80557002af00157d00ac280566402b3c015aa00adf00573802ba0015f000afc00580002c040161900b118058d802c740165600b3200599c02cd80166f00b3a805a2002d180168e00b4a005a5402d58016b000b67005b6004db4016dd00b71805bbc02de8016f800b81805c2c02e220171500b8c005c8c02e580172f00b9a005cd402e6c0173900ba2805d2002e9c0274f00bac805d7404ebc0176200bb4805db002eec0177800bc0805e0802f060178b00bc6805e3802f1e0179100bca809e5802f320179c00bcf005e8004f44017a300bd2805e9c02f50017ac00bd7005ec002f64017b3013da005ed402f6c017b700bdd005eec02f7a017be00be0805f0c04f88017c600be3809f2002f92017cb00be6805f3c06fa2027d2023e9805f5008faa027d7013ec005f6404fb4017db013ee005f7404fbc047df023f0005f8402fc4067e300bf2005f940cfcc047e7023f4009fa40efd4077eb053f6025fb416fdc0e7ef16bf8925fc922fe79d7f4 * 2^0 +
      0x10080080800405802034010390081f804130020b00106e008390041e8021080108e0084780424c0213c010a0008538042a802160010b40085b00431802190010d7008750044000220e0110800887004528022ba01161008b50045bc022e601176008bf00466002344011a4008d38047140239a011d8008ec8047a4023f8011fd0091000489c02458012330091a00491c024900126300938804a14025100128e00948004a7c0256a012b60095e004b60025de0131f00992004c980267a01357009ae004d88026d801370009bc004e200274c013b3009e1004f9c027d4013f000a058050440282e014 * 2^3200)⟩⟩,
   ⟨520567284043,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b60086300435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a000bd080de8802f46017a600bd3805ea802f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b60086300435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009e5004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042c002168010b60086300435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008d58047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200)],
   ⟨18,6,(0x1100a0980505c028300141900a1c005128028a60148200a4580526802944014b400a71005390029e8014fc00a8b0054a802aaa0156f00ab80055e802b0a0158900ad38056b002b82015c700ae700580802c0a0161500b0c80587802c540163600b1b8058fc02c800164800b2680595802cc80166a00b370059bc02cee0167800b45805a4002d2e0169800b54005ad802d6e016ce00b6c009b6802dc2016e800b74805bb802de80171500b8d805c8c02e500174f00bab005d5c02eb20175d013af005d8002ec40176400bb4005db002ee80177600bbe005e2802f180178d00bc7005e4002f240179600bce005e7402f42017a200bd1805e9802f4e017ac00bd7005ec002f64017b300bda005ed802f74017bb00bde805efc02f82017c3013e2005f1402f8c017c700be4005f2402f94017ce00be7805f4006fa2027d2013e9805f5004faa017d600beb809f6402fb4017db00bee009f7404fbc037df023f0009f840afc4037e300bf2005f9406fcc037e7023f4011fa410fd4097eb033f6025fb416fdc0c7ef183f8891fc890fe79d7f4 * 2^0 +
      0x1008008068040a00209401058008368041b8020fe01088008478042780213e010a0008580042d002178010d7008760044000220601107008998044fc022800115d008b00045cc022ec0119e008d38046ac0238a011cd008f38047f4024000121d009118048b80248601253009330049bc0250a012900094f804ad402570012e800979804bec026200131f00993004cdc026ae01378009be804e7802766013ca009ec804fa0027f0014 * 2^3200),
    (0xb3009db004f28027b2013e8009fc00503c0282e0141800a0c8050e0028a60147200a458052680295e014b400a6b805388029c80151400a8b0054a802a7c0155500aae8055bc02b060159200ad60056b802b82015ce00af880580402c040160500b0a80586402c500162a00b1a8058d802c7e0164000b2680599002cd40166f00b3b805a2002d160168d00b4a005a5c02d30016a800b5b005adc02db0016e100b71805ba002dd2016ee00b7a005be802e2a0171b00b94005d3802eae0175d00baf005d8002ec40176400bb4005db002eda0176f00bba005dd402ef80178700bc4005e2c02f180178d00bc8005e4802f2c0179b00bce805e8002f44017a300bd3805ea802f58017b000bd9005ecc02f68017ba013dd805ef802f7e017c000be0805f0c02f88017c500be3005f1c02f90017c900be5005f2c02f9c017d000be8805f4806fa6017d4013ea805f5802fb0017da013ed805f7004fba027de023ef811f8004fc2017e201bf1805f940afcc047e7013f4011fa408fd4067eb043f602dfb412fdc0f7ef16bf888dfc88efe79d7f4 * 2^0 +
      0x40200201a0102800826004160020da0106e0083d0041fc021100108f008498042780214e010b00085a004344021ae010ec008818044cc0227e01140008a5004574022c001176008c50046780234e011ab008e18047140239a011e7008f48047f4024000121d0091180490c024a2012530092f804998025100128e00948004a7c02586012f300981004c7c0264801331009ab804de00273c013 * 2^3200)⟩⟩,
   ⟨3123403704257,11,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x10080080b0040cc020b001060008370041c80211c0108f0084a00427802140010aa0085a0042d80218c010c80086b8043a8021d80110000883804420022160113c008ae8045ac022e601176008bf0046600234e011c5008e6804758023b2011e9008fe0047f402440012330091a0048f00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6d005374029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008550042d00216c010c60086400435c021d4010ec0087b0044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0xa014f200a7a0053f002a2c0153d00aaa8055a402ada0157000ac280566402b3c015ac00adf00570402b8e015ce00ae800580402c040160e00b0c8058ac02c6c0164d00b2b00597002cc80166700b360059b802cea0168800b46005a3802d26016a40135c005b0c02d8a016cf00b68805b5c02db0026da00b70805b8c02dce016ef00b7a005be002df40170300b88805c5402e300171d00b91805cd002e8a0174e013a7805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a000bd080de8802f46017a600bd3805ea802f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe83 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802168010b600863004320021ae010ea008760044000220e0110800885804448022780115d008b58045cc022ec0117e008cc00469c0238a011cd008eb004764023d2011fc008fe804880024660123400922804920024c60127100942804a20025200129f0095a804ad80258c012d800988004c7c02648013350099e804d5c026c401378009c2004e2002732013b3009dc004f00027b6013f000a0880504c0282e0142c00a17005160028b80146b00a4100524802934014ab00a5a00535c029b * 2^3200),
    (0xe014dd00a790053d0029f80151600a9e80555402ad20156d00ab800561402b320159e00ad60056f802b82015c700ae700574002c020160200b0700586402c560163600b2680595802cb80166400b338059b002cdc0167500b44005a3002d1c0169300b52009ae002d86016c500b67805b4402dae016d80136d005b8402dc6016e700b77805bd002df0016fa00b81805c4402e2a0171800b8e805c8c02e680174500ba7009d3c02eac0175b00bae809d7802ec40176800bb4805dd802eee0177800bbf005dfc02f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a000bd080de8802f46017a600bd3805ea802f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe84 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802168010b600863004320021ae010ea008760044000220e0110800885804448022780115d008b58045cc022ec0117e008cc00469c0238a011cd008eb004764023d2011fc008fe80482802440012330091a004914024900126300938804a1402510012900094f804ad40256c012c60096c004c400263e013240099a804cf4026ae01362009bc004e100271001399009d9804ee002780013db009f8005044028260141700a160050b8028b00145c00a35805208029240149a00a558052d0029a * 2^3200)],
   ⟨16,7,(0x1300a0b8050b00285c0145800a2e005208029220149200a4d00529002956014b400a6c005368029d0014f200a7a0053ec029f80151600a9e80555402ad20157000ac280566402b3c015ac00adf00570402b8e015d000b0100586402c6c0164d00b2b00599002cce0166c00b370059d402d180169300b52005ac002d70016c300b62805b6004db4016e100b77805bd002df0016fa00b80805c0c02e2a0171800b8d005c7402e460173100b99005cd002e8a0174f00bab005d6c02eba0176000bb1005da002ed20177200bba005dd402eee0177800bbf005e1402f0e0178d00bc7805e4802f2a0179600bcc005e6402f340179d00bd080de8802f46017a400bd3005e9c02f54017ab00bd8005ec402f64027b301bda005edc02f76017bc00bdf005f0402f86017c400be2805f1c02f94017cd00be7009f3c02fa2037d200be9805f500afaa017d6013eb809f6404fb4017db00bee009f7402fbc017df023f0005f840cfc4067e300bf2005f940cfcc047e7043f4011fa410fd4097eb053f6035fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042a802168010b60086300432002198010d7008750043b0021e0010f6008800044080220e01108008858044480224c0113c008ae8045ac022da01173008bb0045f80230801198008d38046a002366011c5008e6804764023d8011fc008fe80482802440012330091a0048f00248a0126300938804a1402510012900094d004a7c0256a012b600968804b60025b4012e200978804c400263e013240099a804cf4026ae01362009bc004e100271001399009d9804ee002780013db009f2804fc002822014 * 2^3200),
    (0x2c00a17005160028b80148200a4880524802934014a400a558052d0029b0014da00a740053c8029e8014fb00a7e00545802aaa0156900ab800561402b320159e00ad60056f802b8e015ce00ae800580802c320163600b2680595802cb80166400b338059b002cdc0167500b46005a4c02d48016b000b5c005b0c02d8a016d80136d005bbc02de8016f800b7d005c0402e060171500b8c005c6802e3a0172300b98805cc802e680174500ba7805d5802eb60175d00bb0005d8802ed00176900bb9005dd002eea0177700bbc005df802efe0178500bc3805e3402f1e0179200bca805e5802f300179900bcd005e7002f3a017a000bd080de8802f46017a400bd3005e9c02f56017b000bd8805ec802f66017b600bdb805eec02f78017bd00bdf005f0402f86017c400be2805f1c06f90017ca00be6809f3c02fa2037d200be9805f500afaa017d6013eb805f6004fb2027da00bed805f7002fba017de00bef811f800cfc4067e300bf2005f940cfcc047e7043f4011fa410fd4097eb053f6035fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x10080080b0040cc020b001060008370041c80211c0108f0084a00427802140010aa0085a0042d80218c010c80086600435c021d4010ec008780043d80220001102008838044200221601112008930044f0022ba0116b008b68045cc022ec0117e008c20046600234e011a8008d98047140239a011d9008f60047f0023fa0120a009100048cc024680123c0092280498c024e20128500944004a40025340129f0095a804ad8025a2012d80096d004b88025e2013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027ca013f000a0880504c0282e014 * 2^3200)⟩⟩,
   ⟨3937230404603,11,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x80151600a9e80555402ad20156d00ab800561402b320159e00ad60056dc02b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402ca80165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x10080080b0040cc020b001060008370041c80211c0108f0084a00427802140010b00085a0042d80218c010c80086b8043a8021d80110000883804420022160113c008ae8045ac022e601176008bf0046600234e011c5008e6804758023b2011e9008fe0047f402440012330091a004914024900126300938804a1402510012900094f804ad40256c012c60096c004c400263e013240099a804cf4026ae01362009bc004e100271001399009d9804ee002780013db009f8005044028260141700a160050b8028b00145c00a35805208029240149a00a558052d0029ae014dd00a790053d0029f * 2^3200),
    (0x80151600a9e80555402ad20156d00ab800561402b320159e00ad60056dc02b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402ca80165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x10080080b0040cc020b001060008370041c80211c0108f0084a00427802140010b00085a0042d80218c010c80086b8043a8021d80110000883804420022160113c008ae8045ac022e601176008bf0046600234e011c5008e6804758023b2011e9008fe0047f402440012330091a004914024900126300938804a1402510012900094f804ad40256c012c60096c004c400263e013240099a804cf4026ae01362009bc004e100271001399009d9804ee002780013db009f8005044028260141700a160050b8028b00145c00a35805208029240149a00a558052d0029ae014dd00a790053d0029f * 2^3200),
    (0x8014fc00a8b00549002a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48016b00135c005b0c02d8a016cf00b68805b5c02db0026da00b70805b8c02dce016ef00b7a005be002df40170300b88805c5402e300171d00b91805cd002e8a0174e013a7805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe83 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015b700adf00570402b8e015ce00ae800580402c040160e00b0c8058ac02c6c0164d00b2a00595802cb80166400b338059b002cdc0167500b44005a3002d1c0169300b52009ae002d86016c500b67805b4402dae016d80136d005b8402dc6016e700b77805bd002df0016fa00b81805c4402e2a0171800b8e805c8c02e680174500ba7009d3c02eac0175b00bae809d7802ec40176800bb4805dd802eee0177800bbf005dfc02f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe84 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009120048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0xa014f200a7a0053f002a2c0152400a9e80555402ad20156d00ab800561402b320159e00ad60056f802b82015c700ae700574002c020160200b0700586402c560163600b2680595802cb80166400b338059b002cdc0167500b46005a3802d26016a000b52009ae002d86016c500b67805b4402dae016d80136d005b8402dc6016e700b77805bd002df0016fa00b81805c4402e2a0171800b8e805c8c02e680174500ba7009d3c02eac0175b00bae809d7802ec40176800bb4805dd802eee0177800bbf005dfc02f180178d00bc7805e4802f2a02796013cc005e6402f34017a000bd080de8802f46017a600bd3805ea802f56017ac00bd8005ec804f66037b400bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe85 * 2^0 +
      0x8040040580206601058008300041b8020e40108e008478042500213c010a0008580042d00216c010c60086400435c021bc010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009a4804d5c026c401378009c2004e2002732013b3009dc004f00027b6013f000a0880504c0282e0142c00a17005160028b80146b00a4100524802934014ab00a5a00535c029b * 2^3200),
    (0x4014f400a7e00545802a480153d00aaa8055a402ada0157000ac280566402b3c015ac00adb8056f802b82015c700ae700574002c020160200b0700586402c560163600b2680595002cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9002d60026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6805e3c02f2401795013cb009e6002f320179a00bd080de8802f46017a600bd3805ea802f56017ac00bd8005ec804f66037b400bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe86 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109e008500042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0xe014dd00a790053d0029f80151600a920054f402aaa0156900ab68055c002b0a0159900acf0056b002b6e015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165400b2b00597002cc80166700b360059b802cea0168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6805e3c02f2401795013cb009e6002f320179a00bd080de8802f46017a600bd3805ea802f56017ac00bd8005ec804f66037b400bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe87 * 2^0 +
      0x40200202c010330082c004180020dc010720084700423c021280109b0084f00428002160010b40085b00431802190010d7008750043b002200011070088400442c022780115d008b58045cc022ec0117e008cc00469c0238a011cd008eb004764023ba011e9008fe0047f402440012330091a004914024900126300938804a1402510012900094f804ad40256c012c60096c004c400263e013240099a804cf4026ae01362009bc004e100271001399009d9804ee002780013db009f8005044028260141700a160050b8028b00145c00a35805208029240149a00a558052d0029a * 2^3200),
    (0x8014d700a6e8053c8029e8014fc00a8b00549002a7a0155500ab48055b402ae00158500acc80567802b58015b700adf00570402b8e015ce00ae800580402c040160e00b0c8058ac02c6c0164d00b2a00595802cb80166400b338059b002cdc0167500b46005a3802d26016a40135c005b0c02d8a016cf00b68805b5c02db0026da00b70805b8c02dce016ef00b7a005be002df40170300b88805c5402e300171d00b91805cd002e8a0174e013a7805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3402f1e0179200bca809e5804f300179900bcd005e8406f44017a300bd3005e9c02f54017ac00bd8005ec804f66037b400bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe88 * 2^0 +
      0x8040040580206601058008300041b8020e40108c0084700423c021280109b0084f00428002160010b40085b00431802190010d7008750043b002200011070088400442c022780115d008b58045cc022ec0117e008cc00469c0238a011cd008eb004764023ba011e9008fe0047f402440012330091a004914024900126300938804a1402510012900094f804ad40256c012c60096c004c400263e0132400995804cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac0296 * 2^3200)],
   ⟨12,1,0x1072008408042300211e0109b0084f0042d0021bc01100008938045cc022ec0117e008d38047140239a011d4008ee80486c02440012240092f804a000250a012b60095c004b6c026420132b009a4804d38026ae01372009be804e3002746013b3009f8004fe80282e0142e00a2900517802934014a700a57805350029f80152400acc80567c02b6e015c100af080580802c500162a00b1d80595002cc80168c00b46805a3c02d40016a400b58005adc02d70016cd00b6c005b7402dc2016ec00b79005bdc02e060172800bab005d7802ec40176400bbb005dec02f2c0179a00bce005e8002f58017b100bd9005ed802f76017c1013e2005f1404f90017ce00be7805f4002fa2027d300bea005f5c02fb0017da00bed805f7004fba027de00bef809f8004fc2017e2013f1805f9404fcc037e700bf400dfa404fd4037eb053f6029fb410fdc0c7ef0c3f888dfc890fe6ce7f4,
    0x20e4010810084600423c021360109e0085a0043780220001127008b98045d8022fc011a7008e2804734023ba0121b00910004890024be0128000942804a200256c012b80096d804c84026480132600995804d240269c01357009b9004df40271801399009d1804ecc027e00141700a160050b8028a40145e00a4d00529c0295e014d400a920055a402ae00159900acf8056dc02bc20160200b140058ec02c9a0165400b32005a3002d1a0168f00b50005a9002d60016cd00b6c005b7402dd8016f200b7b805c0c02e620175600baf005d8802ec80177600bbb805e1c02f2a0179600bcd005e7002f40017ac00bd9005ed802f76017c1013e2005f1404f90017c900be5805f3c02fa0017d1013e9805f5002faa017d700bec005f6802fb6017dc00bee809f7802fbe027e001bf1005f8c02fca047e7023f4011fa404fd4027eb053f6035fb410fdc0c7ef0bbf888dfc890fe6ce7f4⟩⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem pieces4_ok : ∀ e ∈ pieces4, e.Correct := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def pieces5 : List Entry :=
  [⟨18977800907065531,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008300041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8000040200202c010330082c004180020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400b9c005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008300041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400b9c005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe83 * 2^0 +
      0x40200202c010330082c004180020e40108e008478042500213c010a0008550042c002168010b600863004320021ae010ea008760044000220e01108008858044f0022ba0116b008b98045d8022fc01198008d38047140239a011d6008ec8047a4023f8011fd009100048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200)],
   ⟨21,4,(0xf400a7e00545802aaa0156d00ab800561402b320159e00ad60056c002b82015c700ae700574002bcc015f700b0080580802c1c0161900b0e0058ac02c6c0163c00b2680595802cc80166e00b44005a3002d26016a400b58009ae002d86016c500b64005b5402dae016d80136d005b7802dc2016e300b75805bbc02de8016f800b7d005c0c02e220171500b8b805c6002e3a0172300b9a005ce002e780174200ba2805d3804e9e0175600bac005d6c02eba0275e00bb0005d8802ed00177100bb9805dd002eec0177800bbf005e0402f0a0178d00bc7805e4002f2401795013cb009e6002f320179a00bce005e8402f44017a300bd3005e9c02f58017ae00bd8005ec402f64037b400bdb005ee002f74027bb00bde005ef402f82017c3013e2005f1404f8c017c700be4005f2802f96017cd00be7005f3c02fa0037d101be9011f4c02fa8057d5013eb805f6402fb4037db00bee009f7402fbc047df023f0011f840cfc4017e300bf2005f9402fcc047e7043f4011fa410fd4097eb053f6005fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x200001001008010040200202c010330082c004180020e4010830084700423c021280109e008500042a802160010b40085b00431802190010c90086b8043b002200011060088380442c0227801147008ae8045ac022e601176008bf00469c02380011c5008e6804764023d2011fc008fe80482002440012260091a0048ec0248a012480092b004968024c60128500944004a400252a0129f0095a804ad8025b0012f00097e804c20026200131f00992004ccc0266a0133d009a5004d5c026c401378009bf004e100273a013b3009dc004f00027b6013f000a0880504c0282e0141800a17005124028b00145c00a2e805208029240149a00a558052b002968014d300a6a80535c029e4014 * 2^3200),
    (0x1600aaa8055b402ae00158500acc80567802b58015b000ae080571c02b9c015d000af30057dc02c020160200b0700586402c380162b00b1b0058f002c9a0165600b3200599c02cdc0168800b46005a4c02d48016b00135c005b0c02d8a016c800b6a805b5c02db0026da00b6f005b8402dc6016eb00b77805bd002df0016fa00b81805c4402e2a0171700b8c005c7402e460173400b9c005cf002e840174500ba7009d3c02eac0175800bad805d7404ebc0176000bb1005da002ee20177300bba005de002efc0178100bc2805e3402f1e0179000bc9005e5404f2c0279800bcc805e6802f38017a000bd0805e8802f46017a600bd3805eac02f58017ae00bd8005ec402f64037b400bdb005ee002f74027bb00bde005ef402f82017c300be2005f1402f8c017c700be4005f2802f96017cd00be7005f3c02fa0037d101be9011f4c02fa8057d5013eb805f6002fb2017da01bed805f7004fba017de023ef811f800cfc4017e300bf2005f9402fcc047e7043f4011fa410fd4097eb053f6005fb416fdc167ef18bf8925fc922fe79d7f4 * 2^0 +
      0x100000800804008020100101600819804160020c001072008418042380211e010940084f00428002154010b00085a0042d80218c010c80086480435c021d8011000088300441c022160113c008a3804574022d601173008bb0045f80234e011c0008e2804734023b2011e9008fe0047f40241001220009130048d0024760124500924004958024b40126300942804a2002520012950094f804ad40256c012d800978004bf402610013100098f804c9002666013350099e804d28026ae01362009bc004df8027080139d009d9804ee002780013db009f8005044028260141700a0c0050b80286e0144900a2c005170028ba0148200a4900526802956014ac00a5a00534c029aa014d700a790053d0029f8015 * 2^3200)⟩⟩,
   ⟨79787519018560501,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601058008370041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b0058f802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x8040040580206601058008370041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
    (0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b0058f802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601058008370041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00598002cc80166700b360059b802cea0168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe83 * 2^0 +
      0x8040040580206601058008370041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c02562012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200)],
   ⟨14,3,(0x62009b8804dd0026ea0138f009d0004f14027b6013f000a03805044028300144200a21805170028c40146900a3a8052080290a0148f00a490052ac0295e014b100a5e0053d002a0a0151600a930054b002a760156000ab80055fc02b080159900ad60056d802b94015cb00aea0057a002bfe0161200b140058ac02c7c0164600b2400598002cea0168c00b46805a9002d50016b00135c005b1402da2016d700b6d005b7002dcc016e800b76005bb802dde016f600b7c005be802e060171800b95005cb402e820175600bb1005d8c02ec80176500bb3005d9c02ed40177400bbd005df002f000178700bc4005e3002f1e0179000bc8805e5402f2c0179900bcd005e7402f3c017a000bd3005e9c02f5c017b000bd9005ed002f6c017b700bdc805eec02f78017bf00be1805f1404f8c017c700be5005f3802fa0017d200bea009f5402fac027d7013ec005f6404fb4037db00bee005f7402fbc027df00bf0011f840afc4037e300bf2005f9406fcc047e701bf4009fa40afd4087eb023f6031fb416fdc047ef18bf888dfc922fe79a7f4 * 2^0 +
      0x200a010090080b0040740204c0102d008170040d80206e010420082e8041a8020d6010720084a0042640216c010be00867804388021d6010ed0088b004480022480112f0089e0045080229e01151008a9004554022c60116b008c80046b402368011d2008eb80479402468012410092f80498c025100128a0094d804a7802562012b30095b004af4025a4012d800970804bb002628013240099a004cf4026b0013 * 2^3200),
    (0x100098a004c9002668013350099e804d60026c401371009ba004dd4027080138f009d0004ee0027b6013f000a03805060028840144300a2e005188028d20147500a4780524802956014d700a7e00541402a2c0152600a9600550402ac00157000abf80560c02b0a0159900ad60056d802b7c015c700ae500572c02bd0015ff00b0080584802c7c0164600b2680598002cea0168c00b52005aa002d60016b800b61805b1402da2016da00b6e005b9802dd0016ef00b7b005be002df40170300b8c005c8c02e540172d00ba0805d5802ec40176300bb2805d9802ece0176900bb5005dd002ef40177c00bc0005e3c02f200179100bca805e6002f320179a00bce005e7402f3c017a1013d1005e9002f4c017a700bd7005ec804f68017b600bdb805ee404f76017bc00bdf805f1002f8a027c600be3805f2802f96017ce013e7809f4802fa8027d500beb005f5c02fb0027d9013ed009f6c02fb8017dd00bef011f840cfc4067e300bf2005f9404fcc047e701bf4011fa40afd4097eb023f6015fb40cfdc057ef18bf8891fc922fe79a7f4 * 2^0 +
      0x1005008048040580203a01026008168040b80206c0103700821004174020d40106b0083900425002132010a00085b0042f80219e010e2008750043ac021da01100008838044200222c01120008920044bc0227801142008a7804544022a401155008b18045ac022e601190008d6804748023ae011e5009010048d0024820126300938804a14025100128a0094d804a7802562012b30095a804ad80257a012d20096c004b84025d8013 * 2^3200)⟩⟩,
   ⟨455467221769572743,5,(0x8014fc00a8b0054f402aaa0156900ab68055c002b0a0159900acf0056b002b7c015c100ae380573802ba00160100b0100583802c320162b00b1b00593402cac0165c00b3200599c02cd80166e00b3a805a2002d180168e00b49805a9004d70016c300b62805b3c02da2016d700b6c009b6802dc2016e300b73805bbc02de8016f800b7d005c0c02e220171500b8c005c7402e460173400ba2805d3804e9e0175300bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe80 * 2^0 +
      0x8040040580206601060008370041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e8053c8029e * 2^3200),
   [(0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00ba9805d5802eb60175d013af005d8802ed00176900bbb005ddc02ef00177e00bbf805e3002f1a0178f00bc9005e5404f2c0279800bcc805e6802f38017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe81 * 2^0 +
      0x10080080b0040cc020c00106e008390042380211e010940084f00428002154010b00085a0042d80218c010c80086b8043a8021d80110000883804420022160113c008ae8045ac022e601176008bf0046600233e011a7008e2804734023ac011d9008f48047f0023fa01220009180048cc02468012450092400498c024e20128500944004a400253e012b50095b004b18025b0013100098f804c900266a0133d009ab804d88026f001384009c4004e6402766013b8009e0004f6c027e00141100a0980505c028580142e00a2c005170028d60148200a4900526802956014b400a6b805374029e * 2^3200),
    (0x4014f400a7e00545802a7a0155500ab48055b402ae00158500acc80567802b58015be00ae080571c02b9c015d000b0080580802c1c0161900b158058d802c9a0165600b2e00599002cce0166c00b370059d402d100168c00b47005a4c02d48026b800b61805b1402d9e016d100b6b805b6004db4016e100b71805b9c02dde016f400b7c005be802e060171100b8a805c6002e3a0172300b9a005d1402e9c0274f00bab005d6c02eba0275e00bb1005da002ed20177600bbb805de002efc0177f00bc6005e3402f1e0179200bca809e5804f300179900bcd005e7002f40017a101bd1005e8c02f4c017a700bd5005eac02f58017b000bd9009ecc06f68017b600bdb805ee002f74027bb00bde009ef402f82017c3013e2005f1404f8c017c701be4005f2402f94017cb00be6805f3804f9e017d001be880df4808fa6017d402bea805f5804fae057d8013ec809f6806fb6027dc013ee809f7808fbe047e0023f0819f880cfc6017e400bf2819f9808fce087e8023f4821fa812fd60a7ec06bf682dfb82cfde317f124bf9245fcf3afe82 * 2^0 +
      0x8040040580206601060008370041c80211c0108f0084a00427802140010aa008580042d00216c010c60086400435c021d4010ec0088000441c022100110b0089e004574022d601173008bb0045f802330011a7008e2804734023ac011d9008f48047f0023fa01220009198048d00248a01248009318049c40250a0128800948004a7c0256a012b600963004b60026200131f00992004cd40267a01357009b1004de00270801388009cc804ecc02770013c0009ed804fc0028220141300a0b8050b00285c0145800a2e0051ac029040149200a4d0052ac02968014d700a6e80537c029e * 2^3200)],
   ⟨20,11,(0x5a009c2804e2002766013c0009f4804fc00282a0141700a0f805128028b00148400a4380526802944014b400a69805364029be014e900a790053d802a2c0154100aaa80559002ace0156800ac100560c02b120159200acc80569c02b58015ce00afb8057f002c040160d00b0c80587802c660163500b1b0058dc02c720166400b350059b002cde0167100b3c005a1402d100168c00b49805ac802d76016cb00b6c005b7402dc0016e300b77005bc402de80170300b8a805c5802e3a0173300ba2805d3402e9c0175300bae809d7802ec20176200bb5805db402ee80177600bbc005dec02ef80178a00bca805e5802f3c017a100bd1005e8c02f4e017ac00bd7005ec002f62017b200bda005ed802f76017bc013de805f0402f86027c400be2805f1802f8e027c800be5805f3002f9a017cf00be800df4402fa4037d300bea009f5402fac017d700bec005f6402fb4027db00bee005f7404fbc047df01bf000df8406fc4037e300bf2005f940cfcc047e7023f400dfa40afd4037eb02bf602dfb40cfdc167ef183f8921fc890fe79d7f4 * 2^0 +
      0x1008008050040300201c01015008198040e0020740104a0082b804168020dc01072008478042440213c0109f008580042d002178010c10086400435c021d8010ee008858044500227a0115d008b20045d8023300119f008d080469c02354011c4008e2804734023bc011e9008f5804808024560122e009180048cc024a801267009348049ac024f00127d00944004a400253e012b20095b004b20025a6012e800989804c7c02648013260099b804cec026ae013 * 2^3200),
    (0x74009c4004ecc02780013e900a078050540282e0141f00a2c005170029080148700a4d0052d0029a6014d900a6f8053c8029ec0151400a8b00550402aaa0156700ab400560802b060158500ac900567802b58015ae00ae500573802ba0015f100afb8057f002c040160d00b0c8058cc02c6a0163600b1c80593402cc80166700b350059b002cde0168800b49805a9002d64016b800b62805b2c02d9c016d100b6c005b7402dc0016e300b7a005c5402e3a0172300b99805cd002e6a0174500ba6805d3804e9e0175300bac805d7404ebc0176100bb1005dac02ede0177400bba805dd802ef00178800bc6805e3802f2c0179800bcd005e6c02f380179e00bd0805e8802f46017aa00bd5805eb802f60017b200bda005edc02f74017bb00be0005f0402f86027c400be2809f1802f8e027c800be6005f3404f9e017d001be8805f4806fa6017d4013ea809f5c02fb0017da013ed805f7402fbc047df01bf0011f8406fc4057e300bf2005f940cfcc047e7043f4011fa408fd4077eb04bf6025fb40cfdc167ef0c3f8925fc88efe79d7f4 * 2^0 +
      0x8040040280202a010330081c00415c020b40106e0084700423c02122010940084f00428002160010b40086080431802190010d10086b8043b0021dc01107008858044f4022ba01164008b58045d8023300119f008d080469c02354011c4008e2804734023b2011de008f48047ac023f801202009158048c00246601245009348049ac024fa0128800948004a7c02564012b500961804b20025a6013130098f804c90026620133b009ab804d68026b8013 * 2^3200)⟩⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem pieces5_ok : ∀ e ∈ pieces5, e.Correct := by decide +kernel

private def certified : List Entry := pieces0 ++ pieces1 ++ pieces2 ++ pieces3 ++ pieces4 ++ pieces5

private theorem certified_ok : ∀ e ∈ certified, e.Correct := by
  intro e h
  simp only [certified,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact pieces0_ok e h
  · exact pieces1_ok e h
  · exact pieces2_ok e h
  · exact pieces3_ok e h
  · exact pieces4_ok e h
  · exact pieces5_ok e h

set_option maxRecDepth 8192 in
private theorem contains :
    ∀ q ∈ ([2221, 2357, 4813, 7477, 33347, 38197, 51853, 69499, 133387, 601819, 3148693,
         15845771, 52982021, 538756213, 795217607, 3336809191, 48866499161, 520567284043,
         3123403704257, 3937230404603, 18977800907065531, 79787519018560501,
         455467221769572743] : List ℕ), q ∈ certified.map Entry.q := by
  decide +kernel

end A162657.Eleven.Double

open A162657.Eleven.Double

theorem OMA.solution : OMA.R_oeis_a162657_R1_H2_R2_H2_R1.H2 := by
  intro q a b hq gt hm ha hx hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (contains q hm)
  exact entry_use e (certified_ok e he) hq gt a b ha hx hb
