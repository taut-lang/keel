-- Auto-generated RV64 target-specific Lean 4 delta for `kernel/boot.taut` (`riscv64-freestanding`).
-- Shared target-independent definitions & obligations live in `TautSpecDefsCommon.lean`.
import TautSpecDefsCommon

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace boot

def arch_uart_base  : Int :=
  268435456

-- Taut Obligation: arch_uart_base::ensures_0 [ensures] sha256=a09ae7feb1fda5ba
theorem taut_obl_arch_uart_base_ensures_0  : (let result := arch_uart_base; (result ≤ ARCH_CANONICAL_ADDR_MAX)) := by
  dsimp only [arch_uart_base] at *
  repeat' (first | omega | decide | split | apply And.intro | apply Iff.intro | (apply Bool.eq_iff_iff.mpr; try simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff]) | simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff] at * | dsimp only [ARCH_CANONICAL_ADDR_MAX] at * | intro _h | trivial)

def arch_ram_base  : Int :=
  2147483648

-- Taut Obligation: arch_ram_base::ensures_0 [ensures] sha256=3972d49799743091
theorem taut_obl_arch_ram_base_ensures_0  : (let result := arch_ram_base; ((result ≥ 536870912) ∧ (result ≤ ARCH_CANONICAL_ADDR_MAX))) := by
  dsimp only [arch_ram_base] at *
  repeat' (first | omega | decide | split | apply And.intro | apply Iff.intro | (apply Bool.eq_iff_iff.mpr; try simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff]) | simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff] at * | dsimp only [ARCH_CANONICAL_ADDR_MAX] at * | intro _h | trivial)

def arch_ram_end  : Int :=
  2281701376

-- Taut Obligation: arch_ram_end::ensures_0 [ensures] sha256=8169a906f4dd6da6
theorem taut_obl_arch_ram_end_ensures_0  : (let result := arch_ram_end; ((result ≥ 536887296) ∧ (result ≤ ARCH_CANONICAL_ADDR_MAX))) := by
  dsimp only [arch_ram_end] at *
  repeat' (first | omega | decide | split | apply And.intro | apply Iff.intro | (apply Bool.eq_iff_iff.mpr; try simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff]) | simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff] at * | dsimp only [ARCH_CANONICAL_ADDR_MAX] at * | intro _h | trivial)

def arch_default_frame_pool_base  : Int :=
  2148532224

-- Taut Obligation: arch_default_frame_pool_base::ensures_0 [ensures] sha256=93b16044be614332
theorem taut_obl_arch_default_frame_pool_base_ensures_0  : (let result := arch_default_frame_pool_base; ((result ≥ 536870912) ∧ (result ≤ ARCH_CANONICAL_ADDR_MAX))) := by
  dsimp only [arch_default_frame_pool_base] at *
  repeat' (first | omega | decide | split | apply And.intro | apply Iff.intro | (apply Bool.eq_iff_iff.mpr; try simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff]) | simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff] at * | dsimp only [ARCH_CANONICAL_ADDR_MAX] at * | intro _h | trivial)

def arch_id_code  : Int :=
  243

-- Taut Obligation: arch_id_code::ensures_0 [ensures] sha256=f922685c723fd021
theorem taut_obl_arch_id_code_ensures_0  : (let result := arch_id_code; (result ≤ 255)) := by
  dsimp only [arch_id_code] <;> decide

def arch_name_cstr  : Int :=
  (if (arch_id_code ≤ 255) then 0 else 0)

def MmioUart_arch_default  : Int :=
  arch_uart_base

-- Taut Obligation: MmioUart_arch_default::ret_refinement [ret_refinement] sha256=a05e1d3fd94b4764
theorem taut_obl_MmioUart_arch_default_ret_refinement  : (let result := MmioUart_arch_default; (result ≤ ARCH_CANONICAL_ADDR_MAX)) := by
  dsimp only [MmioUart_arch_default] at *
  repeat' (first | omega | decide | split | apply And.intro | apply Iff.intro | (apply Bool.eq_iff_iff.mpr; try simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff]) | simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq, ite_eq_left_iff, ite_eq_right_iff, imp_false, Decidable.not_not, eq_self, and_true, true_and, true_iff, false_iff] at * | dsimp only [arch_uart_base] at * | dsimp only [ARCH_CANONICAL_ADDR_MAX] at * | intro _h | trivial)

def arch_is_user_syscall_cause (cause : Int) : Bool :=
  (cause == RV64_SCAUSE_ECALL_U)

def arch_syscall_pc_step_for_cause (cause : Int) : Int :=
  (if (cause = RV64_SCAUSE_ECALL_U) then 4 else 0)

end boot
