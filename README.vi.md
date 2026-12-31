# Ngân sách tác động điều khiển số chính xác (EDAB)

[English](README.md) · [Français](README.fr.md) · [Nederlands](README.nl.md) · **Tiếng Việt**

Kim-Phuc Tran. *Exact Digital Actuation Budgets: Residue-Class Certificates for Uniform Quantized Control* (bản thảo nghiên cứu).

EDAB tính chính xác ngân sách chung tối thiểu cho hộp thông tin bất lợi nhất. Mô hình tuyến tính ghép có hệ số hữu tỷ, hệ số khuếch đại đầu vào dạng đường chéo và tác động trên lưới hữu hạn. Bước lưới trạng thái và điều khiển được chọn độc lập. Các lớp thặng dư giúp chỉ xét đại diện cực trị. Một hàng không có tác động khả thi là bằng chứng rằng tăng ngân sách cũng không thể khắc phục.

Nghiên cứu riêng về điều khiển liên tục · [exact-actuation-budgets](https://github.com/kimphuctran/exact-actuation-budgets).

## Bảng kết quả

Sau khi tải hoặc sao chép kho mã, mở [bảng kết quả](docs/results-dashboard.html) trong trình duyệt. Trang hoạt động ngoại tuyến. Chọn **Tiếng Việt** trong trình đơn ở đầu trang.

![Bảng kết quả](docs/images/interface.webp)

Kết quả chuẩn được tính chính xác bằng số hữu tỷ. Ngân sách số bị khuyết cho biết bài toán không khả thi do một hàng rỗng. Các ví dụ ba trạng thái và biên dương so sánh ứng viên theo lớp thặng dư với toàn bộ họ hình hộp cực đại.

## Tái lập kết quả

Dùng Python 3.10 trở lên tại thư mục gốc của kho. Thư viện chuẩn là đủ cho bộ giải, kiểm thử và thí nghiệm.

```bash
python -m unittest discover -s tests -v
python run_experiments.py
python verify_study.py
python -m edab examples/original.json --state-bits 16 --action-bits 16
python -m edab examples/positive_margin.json --state-bits 16 --action-bits 16
```

Tạo lại biểu đồ

```bash
python -m pip install matplotlib numpy
python docs/plot_resolution.py
```

[Bộ giải](edab/certify.py) · [Ví dụ](examples/) · [Kết quả](results/) · [Kiểm thử](tests/)

## Kết quả với bước lưới chung 2⁻¹⁶

| Trường hợp | Hộp thông tin cực đại | Ứng viên | Kết quả chính xác |
|---|---:|---:|---|
| Gốc | 14,689,126,320 | 900 | Hàng rỗng sau 101 lần kiểm tra |
| Biên dương | 14,689,126,320 | 900 | Ngân sách đều tối thiểu 19661/16384 |
| Ba trạng thái có nhiễu | 1,855,471,170,723,841 | 13,824 | Ngân sách đều tối thiểu 169985/131072 |

Cả 240 hợp đồng (hạt giống 20261218) khớp với phép vét cạn độc lập, gồm 107 trường hợp hữu hạn và 133 không khả thi. Có 91 hợp đồng còn khớp với phép liệt kê mọi độ rộng. Cả 8 kiểm thử đạt. Ba chứng chỉ 16 bit đã được kiểm tra lại. Với bước trạng thái 1/16 và ngân sách 1,25, trường hợp biên dương chọn (4,5) bit phần lẻ trong miền 0 đến 6 và cần ngân sách 39/32.

Tính chính xác giả định trạng thái thật nằm trong hộp của mô hình đã khai báo. Khi chạm giới hạn tính toán, kết quả là chưa kết luận. Lưới không bao gồm mọi giá trị IEEE binary32. Kết quả không chứng nhận an toàn công nghiệp hay khả năng chạy trên PLC.
